// Tighten the finite price horizon while preserving every old scalar price.
// The smaller price-search window and the unchanged cutoff preserve all
// previously certified prime charges and successor alternatives.
export function compactPrices(state, original) {
  if (original.terminal) return original;
  const oldScale = BigInt(original.scale);
  const cutoff = BigInt(original.z);
  const oldHorizon = BigInt(original.H);
  const exponent = BigInt(original.e);
  const threes = BigInt(state.c);
  const twiceProduct = 2n * 3n ** (threes + 1n) *
    state.X.reduce((product, factor) => product * BigInt(factor), 1n);
  const stateScale = BigInt(state.D);
  const prices = [original.rate, ...original.costs].map(BigInt);
  const precision = 2n ** 100n;
  const ceil = (numerator, denominator) => (numerator + denominator - 1n) / denominator;
  const max = (a, b) => a > b ? a : b;
  const min = (a, b) => a < b ? a : b;
  const natural = n => n <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(n) : String(n);

  function rounded(scale, horizon) {
    const floor = ceil(2n * scale, horizon - 1n);
    return prices.map(price => max(floor, ceil(price * scale, oldScale)));
  }

  function affordable(scale, horizon, vector) {
    const cap = max(2097153n, min(horizon, 6n * cutoff - 1n));
    const mersenne = 3n * (2n ** exponent - 2n);
    const denominator = cap * mersenne * scale;
    const weightedCost = threes * vector[0] +
      vector.slice(1).reduce((sum, term) => sum + term, 0n);
    const numerator = (mersenne + 8n * cap) * scale + weightedCost * cap * mersenne;
    return (numerator * precision + denominator) * twiceProduct <
      (twiceProduct - stateScale) * precision * denominator;
  }

  if (!affordable(oldScale, oldHorizon, prices)) throw new Error("Original budget failed");
  let lower = 2n;
  let upper = oldHorizon;
  while (lower < upper) {
    const middle = (lower + upper) / 2n;
    if (affordable(oldScale, middle, rounded(oldScale, middle))) upper = middle;
    else lower = middle + 1n;
  }
  const horizon = min(oldHorizon, max(cutoff, lower + max(2n, lower / 16n)));
  for (let bits = 1n; bits <= 128n; bits++) {
    const scale = 2n ** bits;
    const result = rounded(scale, horizon);
    if (!affordable(scale, horizon, result)) continue;
    if (horizon > oldHorizon || result.some((n, i) =>
        n * oldScale < prices[i] * scale || n * (horizon - 1n) < 2n * scale))
      throw new Error("Rounded prices violate the original lower bound or floor");
    return {...original, H: natural(horizon), scale: natural(scale),
      rate: natural(result[0]), costs: result.slice(1).map(natural)};
  }
  throw new Error("No dyadic scale pays for this row");
}
