'use strict';

const popcount = x => x === 0 ? 0 : 1 + popcount(x & (x - 1));
const has = (family, word) => (family & (1 << word)) !== 0;

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function upwardClosure(family, words) {
  let result = 0;
  for (let a = 0; a < words; a++) {
    for (let b = 0; b < words; b++) {
      if (has(family, a) && (a & b) === a) result |= 1 << b;
    }
  }
  return result;
}

function numerator(family, k, pos, den, fixed = -1) {
  let total = 0;
  for (let a = 0; a < (1 << k); a++) {
    if (!has(family, a) || (fixed >= 0 && !(a & (1 << fixed)))) continue;
    const w = popcount(a) - Number(fixed >= 0);
    total += pos ** w * (den - pos) ** (k - Number(fixed >= 0) - w);
  }
  return total;
}

function replay(k) {
  const words = 1 << k;
  const families = 1 << words;
  const up = [], intersections = [], stars = [];
  for (let t = 0; t < k; t++) {
    let family = 0;
    for (let a = 0; a < words; a++) if ((a >> t) & 1) family |= 1 << a;
    stars.push(family);
  }
  for (let i = 0; i < families; i++) {
    up.push(upwardClosure(i, words));
    const pair = new Set();
    for (let a = 0; a < words; a++) {
      for (let b = 0; b < words; b++) {
        if (has(i, a) && has(i, b)) pair.add(a & b);
      }
    }
    intersections.push(Array.from(pair));
  }

  // Build all legal four-edge bit-column patterns directly, before using any set criterion.
  let patterns = [[0, 0, 0, 0]];
  for (let t = 0; t < k; t++) {
    patterns = patterns.flatMap(tuple => Array.from({length: 15}, (_, edges) =>
      tuple.map((a, e) => a | (((edges >> e) & 1) << t))));
  }
  const legal = Array.from({length: families}, () => new Uint8Array(families));
  let compatiblePairs = 0, starTests = 0;
  for (let i = 0; i < families; i++) {
    const forbidden = [];
    const seen = new Set();
    for (const [a, b, c, d] of patterns) {
      if (has(i, a) && has(i, b)) {
        const hit = (1 << c) | (1 << d);
        if (!seen.has(hit)) { seen.add(hit); forbidden.push(hit); }
      }
    }
    for (let j = 0; j < families; j++) {
      const physical = forbidden.every(hit => (j & hit) !== hit);
      const sets = intersections[i].every(x => intersections[j].every(y => (x & y) !== 0));
      check(physical === sets, 'physical squares versus four-set test');
      if (!physical) continue;
      legal[i][j] = 1;
      compatiblePairs++;
      check(numerator(up[i], k, 3, 4) + numerator(up[j], k, 3, 4) <= 6 * 4 ** (k - 1),
        'three-edge marginal test');
      for (let t = 0; t < k; t++) {
        if (!(i & ~stars[t])) continue;
        for (const [a, b] of [[1, 2], [3, 5], [2, 3]]) {
          check(numerator(i, k, a, b, t) + 2 * numerator(j, k, a, b, t) <= 2 * b ** (k - 1),
            'three completions at a missing star');
          starTests++;
        }
      }
    }
  }
  for (let i = 0; i < families; i++) {
    for (let j = 0; j < families; j++) {
      if (legal[i][j]) check(legal[up[i]][up[j]], 'upward closure');
    }
  }

  let testedTuples = 0, equalityTuples = 0;
  const biases = [[1, 2], [3, 5], [2, 3]];
  const masses = biases.map(([a,b]) =>
    Array.from({length: families}, (_, i) => numerator(i, k, a, b)));
  function enumerate(prefix, start) {
    if (prefix.length === 4) {
      testedTuples++;
      const isSingleCopy = prefix.every(f => f === prefix[0]) && stars.includes(prefix[0]);
      if (isSingleCopy) equalityTuples++;
      for (let s = 0; s < biases.length; s++) {
        const [a,b] = biases[s];
        const sum = prefix.reduce((v, i) => v + masses[s][i], 0);
        const bound = 4 * a * b ** (k - 1);
        check(sum <= bound && ((sum === bound) === isSingleCopy), 'density and rigidity');
      }
      return;
    }
    for (let j = start; j < families; j++) {
      if (prefix.every(i => legal[i][j])) enumerate([...prefix, j], j);
    }
  }
  enumerate([], 0);
  return {
    copies: k, pairs: families ** 2, physicalColumnPatterns: patterns.length, compatiblePairs,
    conditionalStarChecks: starTests, unorderedFourDirectionTuples: testedTuples,
    equalityTuples, densityTests: testedTuples * biases.length
  };
}

function logitChecks(k) {
  const words = 1 << k;
  let increasing = 0, tests = 0;
  for (let f = 0; f < (1 << words); f++) {
    if (upwardClosure(f, words) !== f) continue;
    increasing++;
    const grid = [[1,3], [1,2], [3,5], [2,3], [5,7], [3,4], [4,5]];
    for (let j = 1; j < grid.length; j++) {
      const [a,b] = grid[j-1], [c,d] = grid[j];
      const x = BigInt(numerator(f,k,a,b)), y = BigInt(numerator(f,k,c,d));
      const totalX = BigInt(b ** k), totalY = BigInt(d ** k);
      check(x * (totalY-y) * BigInt((b-a)*c) <= y * (totalX-x) * BigInt((d-c)*a),
        'monotonic excess log odds');
      tests++;
    }
  }
  return {copies:k, increasingFamilies:increasing, neighboringBiasTests:tests};
}

const receipt = {
  format: 'copy-aggregation-price-v1',
  pairAndFourDirectionTests: [1,2,3].map(replay),
  oddsTests: [1,2,3,4].map(logitChecks)
};
console.log(JSON.stringify(receipt, null, 2));
