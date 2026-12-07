// Reproduce the integer implications used by the all-but-one convex theorem.
// Run with node audit_counts.mjs.
function audit(limit) {
  const result = {
    largestN: limit, smallCardinalities: 6, totalPalettes: 0,
    classifiedDirectly: 0, neededSingleton: 0, endpointCases: 0,
    smallestStrictMargin: null, outerCutoff: 0, innerCutoff: 0
  };
  function checkCircle(n, c) {
    const margin = 3 * (c - 1) - 2 * n;
    if (c < 8 || margin <= 0) throw Error("insufficient convex survivors");
    result.smallestStrictMargin = Math.min(result.smallestStrictMargin ?? margin, margin);
  }
  for (let n = 11; n <= limit; n++) {
    const m = Math.floor(n / 2);
    for (const h of [n - 1, n]) {
      for (let palette = 1; palette <= m; palette++) {
        result.totalPalettes++;
        if (palette <= Math.floor(h / 2)) {
          result.classifiedDirectly++;
          checkCircle(n, h);
          continue;
        }
        result.neededSingleton++;
        if (n !== 2 * m || palette !== m) throw Error("unsaturated exceptional palette");
        const remaining = n * (n - 1) / 2 - (palette - 1) * (n + 1);
        if (remaining !== 1) throw Error("single edge budget failed");
        for (const c of [h - 1, h]) {
          result.endpointCases++;
          if (palette - 1 > Math.floor(c / 2)) throw Error("deletion retains too many distances");
          checkCircle(n, c);
        }
      }
    }
  }
  // From l+r >= floor(t/2), 6*l and 6*r at most t+k.
  // Their rational relaxation already forces t <= 2k+3 (since 3t-3 <= 2t+2k, t<=2k+3).
  for (const [k, field] of [[24, "outerCutoff"], [10, "innerCutoff"]]) {
    for (let t = 4; t <= 2 * k + 3; t++) {
      if (2 * Math.floor((t + k) / 6) >= Math.floor(t / 2)) result[field] = t;
    }
  }
  if (result.outerCutoff !== 49 || result.innerCutoff !== 21) throw Error("half-period cutoff changed");
  return result;
}
console.log(JSON.stringify(audit(4096), null, 2));
