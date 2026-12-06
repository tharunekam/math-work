// Exact row/column checkerboard-stripe feasibility for a partially oriented
// placement before horizontal coordinates have been recovered. Charges are
// measured in half-cells since every nonzero stripe contribution is even.
export function makeStripeFeasibility(labels) {
  const amounts = labels.map(k => BigInt((k + k % 2) / 2));
  const offset = amounts.reduce((a,b) => a+b, 0n);
  const empty = 1n << offset;
  const cache = new Map([[0, empty]]);
  function signedCharges(mask) {
    const cached = cache.get(mask);
    if (cached !== undefined) return cached;
    const least = mask & -mask;
    const w = amounts[31 - Math.clz32(least)];
    const bits = signedCharges(mask ^ least);
    const result = (bits << w) | (bits >> w);
    if (cache.size > 150000) {cache.clear(); cache.set(0,empty);}
    cache.set(mask,result);
    return result;
  }
  // c is the unknown signed charge of the already X-oriented tiles, d is
  // the known Y charge. A future tile has independent signs in X+Y and X-Y:
  // equal signs select the X orientation, opposite signs the Y orientation.
  // Thus both -c-d and -c+d must be attainable signed sums on the same pool.
  return function feasible(remaining, fixedX, fixedY) {
    const r = signedCharges(remaining);
    const d = BigInt(Math.abs(fixedY));
    return Boolean(signedCharges(fixedX) & (r << d) & (r >> d));
  };
}
