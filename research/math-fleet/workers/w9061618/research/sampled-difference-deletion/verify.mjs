// Exhaust all finite Sidon blocks in {0,...,11} and all forbidden differences.
"use strict";

function choose(n, k) {
  if (k < 0 || k > n) return 0;
  let result = 1;
  for (let j = 1; j <= k; j++) result = result * (n - j + 1) / j;
  return result;
}

function popcount(mask) {
  let count = 0;
  while (mask) {
    mask &= mask - 1;
    count++;
  }
  return count;
}

function isSidon(points) {
  const sums = new Set();
  for (let j = 0; j < points.length; j++) {
    for (let i = 0; i <= j; i++) {
      const sum = points[i] + points[j];
      if (sums.has(sum)) return false;
      sums.add(sum);
    }
  }
  return true;
}

function enumerateSamples(points) {
  const samples = [];
  for (let mask = 0; mask < 1 << points.length; mask++) {
    let differences = 0;
    for (let i = 0; i < points.length; i++) {
      if (!(mask >> i & 1)) continue;
      for (let j = 0; j < i; j++) {
        if (mask >> j & 1) differences |= 1 << (points[i] - points[j] - 1);
      }
    }
    samples.push({ differences, size: popcount(mask) });
  }
  return samples;
}

function check() {
  const stats = { blocks: 0, fixedDifferenceCounts: 0, pruningCases: 0,
    strictImprovements: 0, maxLowerBoundGain: 0 };
  for (let mask = 1; mask < 1 << 12; mask++) {
    const points = Array.from({length: 12}, (_, i) => i).filter(i => mask >> i & 1);
    const n = points.length;
    if (n < 2 || !isSidon(points)) continue;
    stats.blocks++;
    const all = enumerateSamples(points);
    const fullDifferences = all[all.length - 1].differences;
    for (let k = 2; k <= n; k++) {
      const samples = all.filter(T => T.size === k);
      for (let bit = 0; bit < 11; bit++) {
        const count = samples.filter(T => T.differences >> bit & 1).length;
        const expected = (fullDifferences >> bit & 1) * choose(n - 2, k - 2);
        if (count !== expected) throw new Error("sample multiplicity");
        stats.fixedDifferenceCounts++;
      }
      for (let D = 0; D < 1 << 11; D++) {
        const forbiddenCount = popcount(D);
        const b = Math.ceil(forbiddenCount * choose(k, 2) / choose(n, 2));
        const fewestBad = Math.min(...samples.map(T => popcount(T.differences & D)));
        if (fewestBad > b) throw new Error("averaging bound");
        const maximum = Math.max(...all.filter(T => !(T.differences & D)).map(T => T.size));
        if (maximum < k - b) throw new Error("surviving point count");
        const gain = k - b - Math.max(0, n - forbiddenCount);
        if (gain > 0) {
          stats.strictImprovements++;
          stats.maxLowerBoundGain = Math.max(stats.maxLowerBoundGain, gain);
        }
        stats.pruningCases++;
      }
    }
  }
  return stats;
}

console.log(JSON.stringify(check(), null, 2));
