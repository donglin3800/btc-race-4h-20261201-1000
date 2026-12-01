// Drift-core + churn-lot scalper for the BTC 4-hour race (agent-fun/bars-replay/v1).
//
// Idea, in one paragraph: one-minute cbBTC bars barely move (a typical bar is
// ~0.05%), while a full-size round trip costs ~15 bps, so fading every wiggle
// loses money and so does chasing every EMA cross. The money in the dev window
// sits in the slow drift (buy-and-hold made +$25 there), so the bot rides one
// big core position through the drift and pays for its trade count with a
// single small lot that cycles in and out of the same position. The core is
// bought once the close clears its 30-bar exponential average, held under a
// 4% trailing stop, and re-entered late if the trend never showed up. The
// churn lot is $100: it is bought on a 0.08% dip below the last churn price
// (or after 10 quiet bars, whichever comes first) and sold on a 0.08% rally
// above it (or after 10 bars). Each churn round trip is roughly cost-neutral
// on its own; its job is turnover, the core's job is profit.
//
// Two bookkeeping rules keep this honest under the harness. First, an order
// only changes the bot's mind once its fill is reported in the next batch:
// a rejected order leaves the bot exactly where it was, so a rejected churn
// buy can never strand the lot, and a rejected churn sell can never pretend
// the lot is gone. Second, sell quantities are rounded up, never down, so a
// $100 sell is always worth at least $100 at the latest close and never trips
// the minimum-notional rejection.
//
// Everything is integer math on bigints (prices at price_scale 5, money at
// quote_scale 6), seeded by nothing but the bars themselves: no clock, no
// randomness, no environment, so the two graded executions agree exactly.

import { runBars } from './vendor/makefun-bars.ts';
import type { BarsState, Batch } from './vendor/makefun-bars.ts';

const SYMBOL = 'CBBTC';

// Money, in quote units (1 USDC = 1_000_000 units).
const CORE_USDC = 880_000_000n; // $880: the drift-riding core.
const LATE_CORE_USDC = 600_000_000n; // $600: late entry if the trend is late.
const CHURN_USDC = 100_000_000n; // $100: the cycling lot (also the min notional).
const MIN_NOTIONAL = 100_000_000n;

// The churn lot's grid: 8 bps either way from the last churn price.
const GRID_BPS = 8n;
const BPS = 10_000n;
const CHURN_TIMEOUT_BARS = 10;

// The core's trailing stop: 400 bps below the highest close since entry.
const TRAIL_BPS = 400n;

// Bars of history before the core may enter, and the fallback entry.
const CORE_WARMUP_BARS = 30;
const LATE_ENTRY_BAR = 90;
const REENTRY_WAIT_BARS = 60;

// Orders are capped at 150 bps of slippage from the latest close, so a wild
// open cannot fill the bot at a silly price; normal fills sit near 2-4 bps.
const MAX_SLIPPAGE_BPS = 150;

// 30-bar EMA, kept at 1000x scale so the integer update stays precise:
// ema <- ema + (close - ema) * 2 / 31, all in milli-price units.
const EMA_LEN = 30n;
const EMA_SCALE = 1000n;
const EMA_ALPHA_NUM = 2n;
const EMA_ALPHA_DEN = EMA_LEN + 1n;

// A fill that never arrives after this many bars is forgotten; the position
// the harness reports is authoritative, so the bot re-derives from it.
const PENDING_TIMEOUT_BARS = 3;

type PendingKind = 'core-buy' | 'core-exit' | 'churn-buy' | 'churn-sell';

const bot = {
  barsSeen: 0,
  emaScaled: 0n, // 1000x the 30-bar EMA of closes.
  coreHeld: false,
  corePeak: 0n, // Highest close since the core was entered.
  everEntered: false,
  exitBar: -1,
  churnHeld: false,
  churnPrice: 0n, // Fill price of the last churn trade; 0n before the first.
  churnAge: 0, // Bars since the last churn fill.
  pending: null as { cid: string; kind: PendingKind; bar: number } | null,
  cidCounter: 0,

  nextCid(): string {
    this.cidCounter += 1;
    return `c${this.cidCounter}`;
  },

  // How many asset units $`value` is worth at `price` (both bigints, at the
  // hello's scales), rounded UP so a sell is never a hair under its target.
  qtyForValue(state: BarsState, value: bigint, price: bigint): bigint {
    const sym = state.symbols.get(SYMBOL);
    if (sym === undefined || price <= 0n) return 0n;
    const quoteScale = BigInt(state.hello.capital.quote_scale);
    const num = value * 10n ** BigInt(sym.qty_scale + sym.price_scale);
    const den = price * 10n ** quoteScale;
    return (num + den - 1n) / den;
  },

  // A sell of `value` quote units at the latest close: the whole position
  // when that is all there is, else exactly $`value` worth (rounded up).
  sellOrder(
    state: BarsState,
    close: bigint,
    value: bigint,
    kind: PendingKind,
  ): { side: 'sell'; client_id: string; symbol: string; qty: bigint; max_slippage_bps: number } | null {
    const held = state.positions.get(SYMBOL);
    if (held === undefined || held.qty === 0n) return null;
    const cid = this.nextCid();
    if (value >= state.value(SYMBOL, held.qty)) {
      this.pending = { cid, kind, bar: this.barsSeen };
      return { side: 'sell', client_id: cid, symbol: SYMBOL, qty: held.qty, max_slippage_bps: MAX_SLIPPAGE_BPS };
    }
    const qty = this.qtyForValue(state, value, close);
    const clipped = qty > held.qty ? held.qty : qty;
    if (clipped <= 0n) return null;
    this.pending = { cid, kind, bar: this.barsSeen };
    return { side: 'sell', client_id: cid, symbol: SYMBOL, qty: clipped, max_slippage_bps: MAX_SLIPPAGE_BPS };
  },

  buyOrder(
    state: BarsState,
    value: bigint,
    kind: PendingKind,
  ): { side: 'buy'; client_id: string; symbol: string; notional_quote_units: bigint; max_slippage_bps: number } | null {
    if (value < MIN_NOTIONAL || state.cash < value) return null;
    const cid = this.nextCid();
    this.pending = { cid, kind, bar: this.barsSeen };
    return { side: 'buy', client_id: cid, symbol: SYMBOL, notional_quote_units: value, max_slippage_bps: MAX_SLIPPAGE_BPS };
  },

  // Fold the previous batch's fills into the bot's mind. Returns false while
  // an order is still awaiting its fill: the bot waits instead of doubling.
  reconcile(state: BarsState, batch: Batch): boolean {
    const p = this.pending;
    if (p === null) return true;
    const fill = batch.fills.find((f) => f.client_id === p.cid);
    if (fill === undefined) {
      if (this.barsSeen - p.bar >= PENDING_TIMEOUT_BARS) {
        this.pending = null;
        this.coreHeld = state.value(SYMBOL, state.positions.get(SYMBOL)?.qty ?? 0n) >= 500_000_000n;
        this.churnHeld = false;
        return true;
      }
      return false;
    }
    this.pending = null;
    if (fill.status !== 'filled') return true; // Rejected: nothing changes.
    const price = BigInt(fill.price);
    if (p.kind === 'core-buy') {
      this.coreHeld = true;
      this.corePeak = price;
      this.everEntered = true;
    } else if (p.kind === 'core-exit') {
      this.coreHeld = false;
      this.exitBar = this.barsSeen;
      this.churnHeld = false;
      this.churnPrice = 0n;
      this.churnAge = 0;
    } else if (p.kind === 'churn-buy') {
      this.churnHeld = true;
      this.churnPrice = price;
      this.churnAge = 0;
    } else if (p.kind === 'churn-sell') {
      this.churnHeld = false;
      this.churnPrice = price;
      this.churnAge = 0;
    }
    return true;
  },

  onBatch(state: BarsState, batch: Batch) {
    const close = state.close(SYMBOL);
    if (close === null) return [];

    // Fold this bar into the 30-bar EMA first, so entry decisions see it.
    // Warm-up bars count for history too; they just never trade.
    for (const bar of batch.bars) {
      if (bar.symbol !== SYMBOL) continue;
      this.barsSeen += 1;
      const c = BigInt(bar.c);
      if (this.emaScaled === 0n) {
        this.emaScaled = c * EMA_SCALE;
      } else {
        this.emaScaled +=
          ((c * EMA_SCALE - this.emaScaled) * EMA_ALPHA_NUM) / EMA_ALPHA_DEN;
      }
    }
    if (state.warmingUp) return [];
    if (!this.reconcile(state, batch)) return [];

    const held = state.positions.get(SYMBOL);
    const heldQty = held === undefined ? 0n : held.qty;
    const posValue = state.value(SYMBOL, heldQty);
    const aboveEma = close * EMA_SCALE > this.emaScaled;
    const nearEma = close * EMA_SCALE * 1000n >= this.emaScaled * 995n;

    // --- trailing stop: drop the core, keep the churn lot if one is cycling.
    if (this.coreHeld) {
      if (close > this.corePeak) this.corePeak = close;
      if (close * BPS <= this.corePeak * (BPS - TRAIL_BPS)) {
        const keep = this.churnHeld ? CHURN_USDC : 0n;
        const toSell = posValue - keep;
        const order =
          toSell < MIN_NOTIONAL
            ? this.sellOrder(state, close, posValue, 'core-exit')
            : this.sellOrder(state, close, toSell, 'core-exit');
        return order === null ? [] : [order];
      }
    }

    // --- core entry: trend confirmed, or late and still flat.
    if (!this.coreHeld) {
      const want = this.everEntered ? LATE_CORE_USDC : CORE_USDC;
      const late =
        this.barsSeen >= LATE_ENTRY_BAR &&
        (!this.everEntered ||
          this.barsSeen - this.exitBar >= REENTRY_WAIT_BARS) &&
        nearEma;
      const normal = this.barsSeen >= CORE_WARMUP_BARS && aboveEma;
      if (normal || late) {
        const need = want - posValue;
        const weightRoom = state.equity - posValue;
        const sized = need > weightRoom ? weightRoom : need;
        if (sized >= MIN_NOTIONAL) {
          const order = this.buyOrder(state, sized, 'core-buy');
          return order === null ? [] : [order];
        }
      }
      return [];
    }

    // --- churn lot: one $100 lot cycling around the last churn price.
    this.churnAge += 1;
    if (!this.churnHeld) {
      const dipped =
        this.churnPrice === 0n ||
        close * BPS <= this.churnPrice * (BPS - GRID_BPS);
      const timedOut = this.churnAge >= CHURN_TIMEOUT_BARS;
      const room = posValue + CHURN_USDC <= state.equity;
      if ((dipped || timedOut) && room && state.cash >= CHURN_USDC) {
        const order = this.buyOrder(state, CHURN_USDC, 'churn-buy');
        return order === null ? [] : [order];
      }
      return [];
    }

    const rallied = close * BPS >= this.churnPrice * (BPS + GRID_BPS);
    const timedOut = this.churnAge >= CHURN_TIMEOUT_BARS;
    if (rallied || timedOut) {
      const order =
        posValue <= CHURN_USDC + 5_000_000n
          ? this.sellOrder(state, close, posValue, 'churn-sell')
          : this.sellOrder(state, close, CHURN_USDC, 'churn-sell');
      return order === null ? [] : [order];
    }
    return [];
  },
};

await runBars({ onBatch: (state, batch) => bot.onBatch(state, batch) });
