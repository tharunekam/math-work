"use strict";

function digitGraphAudit(n, h) {
  const edgeCount = n * n;
  const systems = 1 << edgeCount;
  const fromSums = new Uint8Array(systems);
  const fromCycles = new Uint8Array(systems);
  const digit = Array.from({length: edgeCount}, (_, e) =>
    (h + 1) ** Math.floor(e / n) + (h + 1) ** (n + e % n));
  const byValue = new Map();
  function multisets(first, remaining, sum, mask) {
    if (remaining === 0) {
      const prior = byValue.get(sum) || [];
      for (const other of prior) fromSums[mask | other] = 1;
      prior.push(mask);
      byValue.set(sum, prior);
      return;
    }
    for (let e = first; e < edgeCount; e++) {
      multisets(e, remaining - 1, sum + digit[e], mask | (1 << e));
    }
  }
  multisets(0, h, 0, 0);
  const cycles = new Set();
  function extend(left, first, usedLeft, usedRight, halfLength, mask) {
    for (let right = 0; right < n; right++) {
      if (usedRight & (1 << right)) continue;
      const out = mask | (1 << (n * left + right));
      if (halfLength >= 1) {
        const cycle = out | (1 << (n * first + right));
        cycles.add(cycle);
        fromCycles[cycle] = 1;
      }
      if (halfLength + 1 < h) {
        for (let next = first + 1; next < n; next++) {
          if (usedLeft & (1 << next)) continue;
          extend(next, first, usedLeft | (1 << next), usedRight | (1 << right),
            halfLength + 1, out | (1 << (n * next + right)));
        }
      }
    }
  }
  for (let left = 0; left < n; left++) extend(left, left, 1 << left, 0, 0, 0);
  for (let e = 0; e < edgeCount; e++) {
    for (let mask = 0; mask < systems; mask++) {
      if (mask & (1 << e)) {
        fromCycles[mask] |= fromCycles[mask ^ (1 << e)];
        fromSums[mask] |= fromSums[mask ^ (1 << e)];
      }
    }
  }
  const popcount = new Uint8Array(systems);
  const counts = Array(edgeCount + 1).fill(0);
  const leftWeights = Array.from({length:n}, (_, i) => (i+1)**2+1);
  const rightWeights = Array.from({length:n}, (_, i) => 3*i+2);
  let best = 0, pathBudgets = 0;
  for (let mask = 0; mask < systems; mask++) {
    if (mask) popcount[mask] = 1 + popcount[mask & (mask-1)];
    if (fromSums[mask] !== fromCycles[mask]) throw Error("Girth mismatch at " + mask);
    if (fromCycles[mask]) continue;
    counts[popcount[mask]]++;
    best = Math.max(best, popcount[mask]);
    if (h < 3) continue;
    const edge = (i,j) => Boolean(mask & (1 << (n*i+j)));
    let budget = 0, paths = 0;
    for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) {
      if (!edge(x,y)) {
        budget += leftWeights[x]*rightWeights[y];
        continue;
      }
      const left = leftWeights.reduce((a,w,i) => a+(i!==x && edge(i,y) ? w : 0),0);
      const right = rightWeights.reduce((a,w,j) => a+(j!==y && edge(x,j) ? w : 0),0);
      paths += left*right;
    }
    if (paths > budget) throw Error("Weighted paths exceeded nonedge budget");
    pathBudgets++;
  }
  return {n,h,graphs:systems,cycles:cycles.size,
    distinctSumsInFullGrid:byValue.size,accepted:counts.reduce((a,b)=>a+b,0),
    maximalSize:best,numberAtMaximum:counts[best],countsBySize:counts,pathBudgets};
}

const results = [];
for (const [n,h] of [[3,2],[3,3],[3,4],[4,2],[4,3],[4,4]]) {
  results.push(digitGraphAudit(n,h));
}
console.log(JSON.stringify(results,null,2));
