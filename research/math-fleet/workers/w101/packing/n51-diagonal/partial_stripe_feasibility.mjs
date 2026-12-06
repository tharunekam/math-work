// Exact row/column checkerboard-stripe feasibility for a partially oriented
// placement before horizontal coordinates have been recovered. Charges are
// measured in half-cells since every nonzero stripe contribution is even.
export function makeStripeFeasibility(labels, useActiveCut = false) {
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
  return function feasible(remaining, fixedX, fixedY, line, trace) {
    const r = signedCharges(remaining);
    const d = BigInt(Math.abs(fixedY));
    const allowed = signedCharges(fixedX) & (r << d) & (r >> d);
    if (!allowed || !useActiveCut || trace === undefined) return Boolean(allowed);

    // Each already covered horizontal row has equally many even and odd
    // columns. For its odd-width intervals, the left-endpoint signs sum to
    // zero; consequently exactly half the active odd-width rectangles have
    // positive sign. All horizontal charge below this line already cancels.
    // The fixed rectangles' remaining charge is the signed sum of their
    // protruding heights above the line. Test that possible set as well.
    const heights = [];
    let total = 0;
    for (const [, start, width, height] of trace) {
      const remainder = start + height - line;
      if (width % 2 && start <= line && remainder > 0) {
        heights.push(remainder); total += remainder;
      }
    }
    if (heights.length % 2 || total % 2) return false;
    const positive = heights.length / 2, sums = Array(positive + 1).fill(0n);
    sums[0] = 1n;
    let processed = 0;
    for (const height of heights) {
      processed++;
      for (let k = Math.min(positive, processed); k > 0; k--)
        sums[k] |= sums[k - 1] << BigInt(height);
    }
    const origin = offset - BigInt(total / 2);
    if (origin < 0n) throw Error("Active heights exceed the complete stripe weights");
    return Boolean(allowed & (sums[positive] << origin));
  };
}
