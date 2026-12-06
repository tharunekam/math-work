'use strict';

// Run after verify.cjs. Input data can be regenerated from the two explicit STS(13) models.
function packingExtremum(previous) {
  const {triangleCap, evenLower, maximumEdges, models} = previous;
  function assert(test, label) { if (!test) throw new Error(label); }
  assert(maximumEdges === 95 && models[1].packingCertificate.edgeUpper === 94, 'input edge bounds');
  // Enumerate the only candidate 2-by-2 orbit totals for a hypothetical 95 edges
  // between two cyclic systems. Every line neighborhood has 3s + 2d <= 9.
  const exceptionalTables = [];
  for (let a = 0; a <= 39; a++) for (let b = 0; b <= 39; b++) {
    for (let c = 0; c <= 39; c++) {
      const d = 95 - a - b - c;
      if (d < 0 || d > 39) continue;
      if ([3*a + 2*b, 3*a + 2*c, 3*b + 2*d, 3*c + 2*d].every(x => x <= 117)) {
        exceptionalTables.push([a,b,c,d]);
      }
    }
  }
  assert(JSON.stringify(exceptionalTables) === '[[29,15,15,36],[30,13,13,39]]', 'cyclic orbit totals');
  // Each full dense row has one scarce neighbor, which fixes its three dense neighbors.
  // Positive column sums in the dense subgraph are all three in both tables.
  const identicalRowMultiplicities = [[3,3,2,2,2],[3,3,3,3,1]];
  for (const weights of identicalRowMultiplicities) {
    for (const small of weights.filter(w => w < 3)) {
      const other = weights.slice();
      other.splice(other.indexOf(small), 1);
      const attainable = new Set([small]);
      for (const w of other) for (const v of [...attainable]) attainable.add(v+w);
      assert(!attainable.has(3), 'small positive row group cannot fill a degree-three column');
    }
  }
  const uniformEdgeUpper = maximumEdges - 1;
  const momentBudget = 3 * uniformEdgeUpper;
  const refinedMaxima = [];
  for (let t = 2; t <= 13; t++) {
    const height = Math.min(t, 17 - t);
    const remaining = 169 - t;
    const budget = momentBudget - t * (t - 1) / 2;
    // dp[n][b] bounds flags using n matches at pair-moment cost at most b.
    const dp = Array.from({length: remaining + 1}, () => new Int16Array(budget + 1).fill(-1));
    dp[0].fill(0);
    for (let n = 1; n <= remaining; n++) {
      for (let k = 1; k <= Math.min(height, n); k++) {
        const cost = k * (k - 1) / 2;
        for (let b = cost; b <= budget; b++) {
          if (dp[n - k][b - cost] >= 0) {
            dp[n][b] = Math.max(dp[n][b], dp[n - k][b - cost] + triangleCap[k]);
          }
        }
      }
    }
    refinedMaxima.push({t, triangles: triangleCap[t] + dp[remaining][budget]});
  }
  const refinedPairUpper = Math.max(...refinedMaxima.map(v => v.triangles));
  const refinedUnorderedLower = Math.ceil(evenLower / (2 * refinedPairUpper));
  assert(refinedPairUpper === 527 && refinedUnorderedLower === 2495, 'two-budget bound');
  const largestNineLimits = [];
  const dpNine = Array.from({length: 161}, () => new Int16Array(momentBudget - 35).fill(-1));
  dpNine[0].fill(0);
  for (let n = 1; n <= 160; n++) for (let k = 1; k <= Math.min(n, 7); k++) {
    const cost = k * (k - 1) / 2;
    for (let b = cost; b <= momentBudget - 36; b++) {
      if (dpNine[n - k][b - cost] >= 0) {
        dpNine[n][b] = Math.max(dpNine[n][b], dpNine[n - k][b - cost] + triangleCap[k]);
      }
    }
  }
  for (let e = 0; e <= 7; e++) {
    largestNineLimits.push(triangleCap[9] + e * triangleCap[8] + dpNine[160 - 8 * e][momentBudget - 36 - 28 * e]);
  }
  const saturatedPairUpper = Math.max(...largestNineLimits, ...refinedMaxima.filter(x => x.t !== 9).map(x => x.triangles));
  const saturatedUnorderedLower = Math.ceil(evenLower / (2 * saturatedPairUpper));
  assert(saturatedPairUpper === 520 && saturatedUnorderedLower === 2529, 'saturated bound');
  return {exceptionalTables, identicalRowMultiplicities, uniformEdgeUpper, momentBudget,
    maximaByLargest: refinedMaxima.map(({t, triangles}) => ({
      largest: t, flags: t === 9 ? Math.max(...largestNineLimits) : triangles
    })), largestNineLimits, saturatedPairUpper, saturatedUnorderedLower};
}

if (require.main === module) {
  console.log(JSON.stringify(packingExtremum(require('./receipt.json')), null, 2));
}
module.exports = {packingExtremum};
