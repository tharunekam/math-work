// Reproduce the sharp Lindström product endpoint and its finite lag inequality.
// Run with node verify_short_endpoint.mjs.
function replay() {
  let parameterPairs = 0;
  let boundaryPairs = 0;
  for (let t = 2n; t <= 512n; t++) {
    const r = t - 1n;
    for (let m = 0n; m < t; m++) {
      const twiceP = r * t * (2n * m + 1n);
      const delta = twiceP ** 2n - 4n * r * t * (t * m) ** 2n;
      const factored = r * t ** 2n * (4n * m * (r - m) + r);
      if (delta !== factored || delta <= 0n) throw Error("endpoint identity");
      parameterPairs++;
      if (m === r) boundaryPairs++;
    }
  }
  let surplusTests = 0;
  let surplusBoundaryTests = 0;
  for (let t = 1n; t <= 32n; t++) {
    for (let s = 1n; s <= 8n; s++) {
      const r = t * s - 1n;
      if (r === 0n) continue;
      for (let m = 0n; m <= s * r; m++) {
        const twiceP = r * t * (2n * m + s);
        const delta = twiceP ** 2n - 4n * r * (r + 1n) * (t * m) ** 2n;
        const factored = r * t ** 2n * (4n * m * (s * r - m) + r * s ** 2n);
        if (delta !== factored || delta <= 0n) throw Error("surplus endpoint identity");
        surplusTests++;
        if (m === s*r) surplusBoundaryTests++;
      }
    }
  }
  let sidonSets = 0;
  let testedLags = 0;
  let allSubsets = 0;
  const h = [];
  for (let n = 0; n <= 16; n++) {
    let largest = 0;
    for (let mask = 0; mask < 2 ** n; mask++) {
      allSubsets++;
      const A = Array.from({length: n}, (_, i) => i + 1).filter(a => mask >> (a - 1) & 1);
      const sums = new Set();
      let ok = true;
      for (let i = 0; ok && i < A.length; i++) {
        for (let j = i; j < A.length; j++) {
          const s = A[i] + A[j];
          if (sums.has(s)) { ok = false; break; }
          sums.add(s);
        }
      }
      if (!ok) continue;
      sidonSets++;
      largest = Math.max(largest, A.length);
      for (let r = 0; r < A.length; r++) {
        const diffs = [];
        for (let d = 1; d <= r; d++) {
          for (let i = 0; i + d < A.length; i++) diffs.push(A[i+d] - A[i]);
        }
        const P = r*A.length - r*(r+1)/2;
        if (diffs.length !== P || new Set(diffs).size !== P || P*(P+1) > r*(r+1)*n) {
          throw Error("finite lag inequality");
        }
        testedLags++;
      }
    }
    h.push(largest);
  }
  let exactSizeTests = 0;
  for (let t = 2; t <= 16; t++) {
    for (let m = 0; m < t && (t*m)**2 < h.length; m++) {
      if (h[(t*m)**2] >= t*(m+1)) throw Error("exact cardinal endpoint");
      exactSizeTests++;
    }
  }
  return {parameterPairs, boundaryPairs, surplusTests, surplusBoundaryTests, allSubsets, sidonSets, testedLags, exactSizeTests, h};
}

console.log(JSON.stringify({arithmetic: "BigInt identities, integer subset enumeration, V8 replay", ...replay()}, null, 2));
