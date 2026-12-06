'use strict';

// Run with Node.js. No external package, network resource, or randomized search is used.
function midpointFlags() {
  function assert(condition, label) {
    if (!condition) throw new Error(label);
  }

  function sorted(triple) {
    return triple.slice().sort((a, b) => a - b);
  }

  const cyclic = [];
  for (let i = 0; i < 13; i++) {
    for (const base of [[0, 1, 4], [0, 2, 7]]) {
      cyclic.push(sorted(base.map(x => (x + i) % 13)));
    }
  }
  const removed = [[0, 1, 4], [0, 2, 7], [2, 4, 9], [1, 7, 9]];
  const added = [[1, 4, 9], [2, 7, 9], [0, 1, 7], [0, 2, 4]];
  const changed = cyclic.filter(line => !removed.some(old => old.join() === line.join())).concat(added);

  function census(blocks) {
    assert(blocks.length === 26, 'number of lines');
    const product = Array.from({length: 13}, (_, i) =>
      Array.from({length: 13}, (_, j) => i === j ? i : -1));
    for (const line of blocks) {
      assert(new Set(line).size === 3, 'degenerate line');
      for (const a of line) for (const b of line) {
        if (a === b) continue;
        assert(product[a][b] === -1, 'pair lies on two lines');
        product[a][b] = line.find(x => x !== a && x !== b);
      }
    }
    assert(product.every(row => row.every(x => x >= 0)), 'uncovered pair');
    const counts = {'1111122': 0, '0111222': 0, '1111113': 0};
    const twoCenterScores = {crossing: {}, disjoint: {}};
    const threeCenterScores = {};
    const heavyPartnerCapacity = [0, 0, 0, 0];
    function addScore(histogram, score) {
      histogram[score] = (histogram[score] || 0) + 1;
    }
    for (let i = 0; i < blocks.length; i++) for (let j = 0; j < i; j++) {
      const first = blocks[i], second = blocks[j];
      if (first.some(a => second.includes(a))) continue;
      const buckets = new Array(13).fill(0);
      for (const a of first) for (const b of second) buckets[product[a][b]]++;
      const profile = buckets.filter((_, x) => !first.includes(x) && !second.includes(x))
        .sort((a, b) => a - b).join('');
      assert(Object.hasOwn(counts, profile), 'unrecognized midpoint profile');
      counts[profile]++;
      const external = Array.from({length: 13}, (_, x) => x)
        .filter(x => !first.includes(x) && !second.includes(x));
      for (let h = 0; h < external.length; h++) for (let k = 0; k < h; k++) {
        const z = external[h], w = external[k], third = product[z][w];
        const crossing = first.includes(third) || second.includes(third);
        addScore(crossing ? twoCenterScores.crossing : twoCenterScores.disjoint,
          buckets[z] + buckets[w]);
      }
      for (let mask = 0; mask < 1 << external.length; mask++) {
        const heavy = external.filter((_, i) => mask & (1 << i));
        let feasible = true;
        for (let i = 0; i < heavy.length; i++) for (let j = 0; j < i; j++) {
          const third = product[heavy[i]][heavy[j]];
          if (!external.includes(third) || heavy.includes(third)) feasible = false;
        }
        if (!feasible) continue;
        for (const z of heavy) {
          const saturated = heavy.filter(w => w !== z && buckets[z] + buckets[w] === 4).length;
          heavyPartnerCapacity[buckets[z]] = Math.max(heavyPartnerCapacity[buckets[z]], saturated);
        }
      }
      for (const thirdLine of blocks) {
        if (thirdLine.every(x => external.includes(x))) {
          addScore(threeCenterScores, thirdLine.reduce((total, x) => total + buckets[x], 0));
        }
      }
    }
    assert(Object.values(counts).reduce((a, b) => a + b, 0) === 130, 'line pairs');
    assert(Math.max(...Object.keys(twoCenterScores.crossing).map(Number)) === 3, 'joined centers meet a line');
    assert(Math.max(...Object.keys(twoCenterScores.disjoint).map(Number)) === 4, 'joined centers avoid both lines');
    const minimumLines = new Array(14).fill(Infinity);
    for (let mask = 0; mask < 2 ** 13; mask++) {
      const subset = new Set(Array.from({length: 13}, (_, x) => x).filter(x => mask & (1 << x)));
      const lineCount = blocks.filter(line => line.every(x => subset.has(x))).length;
      minimumLines[subset.size] = Math.min(minimumLines[subset.size], lineCount);
    }
    assert(Math.max(...Object.keys(threeCenterScores).map(Number)) === 5, 'third line transversal maximum');
    const packings = [];
    for (let i = 0; i < 26; i++) for (let j = 0; j < i; j++) {
      for (let k = 0; k < j; k++) for (let h = 0; h < k; h++) {
        const indices = [h, k, j, i];
        if (new Set(indices.flatMap(index => blocks[index])).size === 12) packings.push(indices);
      }
    }
    let packingCertificate;
    if (packings.length === 13) {
      const scarce = blocks.map((_, i) => i).filter(i => packings.filter(a => a.includes(i)).length === 1);
      assert(scarce.length === 13, 'scarce line class');
      assert(packings.every(a => a.filter(i => scarce.includes(i)).length === 1), 'one scarce line per full packing');
      packingCertificate = {packings: 13, scarce: scarce.map(i => blocks[i]), edgeUpper: 95};
    } else {
      assert(packings.length === 8, 'noncyclic full packing count');
      const hittingSet = [6, 10, 21, 23];
      assert(packings.every(a => a.some(i => hittingSet.includes(i))), 'four-line hitting set');
      packingCertificate = {packings: 8, hittingSet: hittingSet.map(i => blocks[i]), edgeUpper: 94};
    }
    assert(heavyPartnerCapacity.every((v, h) => v <= [0, 1, 2, 1][h]), 'heavy two-center capacities');
    const choices = [];
    for (let mask = 0; mask < 1 << packings.length; mask++) {
      const uses = new Uint8Array(26);
      let size = 0;
      for (let i = 0; i < packings.length; i++) if (mask & (1 << i)) {
        size++;
        for (const lineIndex of packings[i]) uses[lineIndex]++;
      }
      choices.push({size, uses});
    }
    choices.sort((a, b) => b.size - a.size);
    const saturationHistogram = {};
    for (let mask = 0; mask < 1 << 13; mask++) {
      const included = x => (mask & (1 << x)) !== 0;
      if (Array.from({length: 13}, (_, x) => x).filter(included).length !== 9) continue;
      const capacity = blocks.map(line => [0, 1, 2, 1][line.filter(included).length]);
      const feasible = choices.find(choice => capacity.every((n, i) => choice.uses[i] <= n));
      addScore(saturationHistogram, feasible.size);
    }
    assert(Math.max(...Object.keys(saturationHistogram).map(Number)) === 7, 'eight-point partner bound');
    return {counts, twoCenterScores, threeCenterScores, minimumLines, packingCertificate,
      heavyPartnerCapacity, saturationHistogram};
  }

  const models = [census(cyclic), census(changed)];
  assert(models[0].counts['1111113'] === 0 && models[1].counts['1111113'] === 10, 'two nonisomorphic designs');
  const planes = 1463, disjointPerPlane = 240;
  const exteriorLines = 2120, sumDegree = 3120;
  const meanFloor = Math.floor(sumDegree / exteriorLines);
  const remainder = sumDegree % exteriorLines;
  const sumSquares = (exteriorLines - remainder) * meanFloor ** 2
    + remainder * (meanFloor + 1) ** 2;
  const lowerEdgesPerPlane = 2 * sumSquares;
  const low = 24, high = 24 + 2 * 12 * Math.floor(10 / 3);
  const correction = models.map(w => 4 * low * w.counts['0111222'] - 2 * high * w.counts['1111113']);
  const threeTimesLower = planes * (4 * lowerEdgesPerPlane + Math.min(...correction) - 169 * disjointPerPlane);
  const evenLower = 2 * Math.ceil(threeTimesLower / 6);
  assert(evenLower === 2629500, 'ordered flag bound');
  for (let s = 0; s <= 13; s++) {
    assert(s * (s - 2) * (s - 3) >= 0, 'pointwise third moment');
  }
  const triangleCap = Array.from({length: 14}, (_, s) =>
    s * (s - 1) * (s - 2) / 6 - Math.min(...models.map(m => m.minimumLines[s])));
  const maximaByLargest = [];
  for (let t = 2; t <= 13; t++) {
    const cap = Math.min(t, 17 - t);
    const remaining = 169 - t;
    const dp = new Array(remaining + 1).fill(-Infinity);
    dp[0] = 0;
    for (let total = 1; total <= remaining; total++) {
      for (let k = 1; k <= Math.min(cap, total); k++) {
        dp[total] = Math.max(dp[total], triangleCap[k] + dp[total - k]);
      }
    }
    maximaByLargest.push({t, cap, triangles: triangleCap[t] + dp[remaining]});
  }
  const fixedPairUpper = Math.max(...maximaByLargest.map(x => x.triangles));
  const unorderedPairLower = Math.ceil(evenLower / (2 * fixedPairUpper));
  assert(fixedPairUpper === 1117 && unorderedPairLower === 1178, 'pair support bounds');
  const maximumEdges = Math.max(...models.map(m => m.packingCertificate.edgeUpper));
  const momentBudget = 3 * maximumEdges;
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
  assert(refinedPairUpper === 528 && refinedUnorderedLower === 2491, 'two-budget bound');
  const largestNineLimits = [];
  const dpNine = Array.from({length: 161}, () => new Int16Array(250).fill(-1));
  dpNine[0].fill(0);
  for (let n = 1; n <= 160; n++) for (let k = 1; k <= Math.min(n, 7); k++) {
    const cost = k * (k - 1) / 2;
    for (let b = cost; b < 250; b++) {
      if (dpNine[n - k][b - cost] >= 0) {
        dpNine[n][b] = Math.max(dpNine[n][b], dpNine[n - k][b - cost] + triangleCap[k]);
      }
    }
  }
  for (let e = 0; e <= 7; e++) {
    largestNineLimits.push(triangleCap[9] + e * triangleCap[8] + dpNine[160 - 8 * e][249 - 28 * e]);
  }
  const saturatedPairUpper = Math.max(...largestNineLimits, ...refinedMaxima.filter(x => x.t !== 9).map(x => x.triangles));
  const saturatedUnorderedLower = Math.ceil(evenLower / (2 * saturatedPairUpper));
  assert(saturatedPairUpper === 521 && saturatedUnorderedLower === 2524, 'saturated bound');
  return {models, planes, disjointPerPlane, exteriorLines, sumDegree, sumSquares,
    largestNineLimits, saturatedPairUpper, saturatedUnorderedLower,
    maximumEdges, momentBudget, refinedMaxima, refinedPairUpper, refinedUnorderedLower,
    triangleCap, maximaByLargest, fixedPairUpper, unorderedPairLower,
    lowerEdgesPerPlane, disjointExtensionsPerSide: [low, high],
    correction, threeTimesLower, evenLower, allFlags: planes * 120 * 260};
}

console.log(JSON.stringify(midpointFlags(), null, 2));
