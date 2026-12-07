"use strict";

function selected(mask, start, width) {
  return Array.from({length: width}, (_, i) => i)
    .filter(i => mask & (1 << i))
    .map(i => start + i);
}

function popcount(mask) {
  let n = 0;
  for (; mask; mask &= mask - 1) ++n;
  return n;
}

const totals = {prefixes: 0, countIdentities: 0, twoRowWindows: 0, disjointCapacityChecks: 0};
for (let H = 0; H <= 5; ++H) {
  const width = H + 1, size = 1 << width;
  const futureMasks = Array.from({length: size}, (_, i) => i);
  for (let prefix = 0; prefix < size; ++prefix) {
    totals.prefixes++;
    const A = selected(prefix, 0, width);
    const rows = Array.from({length: width}, (_, i) => {
      const n = H + 1 + i;
      let mask = 0, base = 0;
      for (const a of A) {
        const x = n - a;
        if (x > H) mask |= 1 << (x - H - 1);
        else if (x >= 0 && (prefix & (1 << x))) ++base;
      }
      return {n, mask, base};
    });
    for (const x of futureMasks) {
      const S = prefix | (x << width);
      for (const {n, mask, base} of rows) {
        let count = 0;
        for (let a = 0; a <= n; ++a) count += ((S >> a) & 1) * ((S >> (n - a)) & 1);
        if (count !== base + 2 * popcount(x & mask)) throw Error("ordered-pair decomposition");
        totals.countIdentities++;
      }
    }
    for (let i = 0; i < width; ++i) {
      for (let j = i + 1; j < width; ++j) {
        const p = rows[i].mask, q = rows[j].mask;
        const a = popcount(p & ~q), b = popcount(q & ~p), c = popcount(p & q);
        const possible = futureMasks.map(x => [popcount(x & p), popcount(x & q)]);
        for (let lp = 0; lp <= a + c; ++lp) for (let up = lp; up <= a + c; ++up)
          for (let lq = 0; lq <= b + c; ++lq) for (let uq = lq; uq <= b + c; ++uq) {
            const predicts = Math.max(0, lp - a, lq - b) <= Math.min(c, up, uq);
            const found = possible.some(([v, w]) => lp <= v && v <= up && lq <= w && w <= uq);
            if (predicts !== found) throw Error("two-row equivalence");
            totals.twoRowWindows++;
          }
        if (p & q) continue;
        for (const d of rows) {
          if (d === rows[i] || d === rows[j]) continue;
          for (let u = 0; u <= a; ++u) for (let v = 0; v <= b; ++v) {
            const predicts = popcount(d.mask & ~(p | q))
              + Math.min(u, popcount(d.mask & p)) + Math.min(v, popcount(d.mask & q));
            const found = Math.max(...futureMasks.filter(x => popcount(x & p) <= u && popcount(x & q) <= v)
              .map(x => popcount(x & d.mask)));
            if (predicts !== found) throw Error("three-row capacity");
            totals.disjointCapacityChecks++;
          }
        }
      }
    }
  }
}
console.log(JSON.stringify(totals));
