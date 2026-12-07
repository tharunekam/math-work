// Exact dyadic collision counts for surviving odd composite residuals. Run with Node 18+.
function collisionCounts(Y, width) {
  const lo = Y * Y, hi = 2 * lo;
  if (Math.pow(Y - width, 3) <= hi) throw Error("range does not guarantee two prime factors");
  const least = new Uint32Array(hi + 1);
  for (let p = 3; p * p <= hi; p += 2) {
    if (least[p]) continue;
    for (let m = p * p; m <= hi; m += 2 * p) if (!least[m]) least[m] = p;
  }
  const fib = [1, 2];
  while (fib.at(-1) < hi) fib.push(fib.at(-1) + fib.at(-2));
  const values = new Set();
  for (const f of fib) for (const g of fib) {
    if (f + g * g > hi) break;
    if (f % 2 || g % 2) values.add(f + g * g);
  }
  const shifts = [...values].sort((a, b) => a - b);
  const byInput = new Map();
  let incidences = 0;
  for (let r = 9; r <= hi; r += 2) {
    const p = least[r];
    if (!p || (p + width) ** 2 < lo) continue;
    const q = r / p;
    const k = (p + q) / 2, v = (q - p) / 2;
    for (const h of shifts) {
      const n = r + h;
      if (n > hi || n > (p + width) ** 2) break;
      if (n < lo) continue;
      if (least[q] || n !== k*k - v*v + h) throw Error("factorization mismatch");
      if (!byInput.has(n)) byInput.set(n, []);
      byInput.get(n).push({k, v, h});
      incidences++;
    }
  }
  let equalGaps = 0, unequalGaps = 0, repeatedInputs = 0;
  for (const group of byInput.values()) {
    if (group.length > 1) repeatedInputs++;
    for (let i = 0; i < group.length; i++) for (let j = 0; j < i; j++) {
      const a = group[i], b = group[j];
      const centerDiff = (b.k - a.k) * (b.k + a.k);
      const E = centerDiff + b.h - a.h;
      if (a.h === b.h || E !== (b.v - a.v) * (b.v + a.v)) throw Error("collision identity");
      if (E === 0) {
        if (b.k === a.k || b.v !== a.v || centerDiff !== a.h - b.h) throw Error("degenerate case");
        equalGaps++;
      } else unequalGaps++;
    }
  }
  const excess = incidences - byInput.size;
  if (excess > equalGaps + unequalGaps) throw Error("second-moment bound");
  return {Y, width, incidences, distinctInputs: byInput.size, repeatedInputs, excess,
    unorderedEqualGapPairs: equalGaps, unorderedUnequalGapPairs: unequalGaps};
}

for (const [Y, width] of [[100,4],[100,16],[200,12],[200,35],[400,20],[400,50]]) console.log(JSON.stringify(collisionCounts(Y,width)));
