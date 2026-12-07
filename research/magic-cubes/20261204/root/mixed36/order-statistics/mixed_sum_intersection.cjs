"use strict";

// Each integer formed here is below 2^53. The largest sum is 81000^3+80999^3.
function enumerateSumIntersection() {
  const H = 100000;
  const T = 81000;
  const cube = n => n * n * n;
  const minSum = cube(H + 1);
  const maxSum = cube(T) + cube(T - 1);

  function visitMiddles(visit) {
    for (let t = 2; t <= T; t++) {
      for (let s = t - 1; s >= 1; s--) {
        const sum = cube(s) + cube(t);
        if (sum <= minSum) break;
        visit(s, t, sum);
      }
    }
  }

  let middlePairs = 0;
  visitMiddles(() => { middlePairs++; });
  const sums = new Float64Array(middlePairs);
  const mask = (2 ** 26) - 1;
  const bits = new Uint32Array((mask + 1) / 32);
  let position = 0;
  visitMiddles((s, t, sum) => {
    sums[position++] = sum;
    const residue = sum & mask;
    bits[residue >>> 5] |= 1 << (residue & 31);
  });
  sums.sort();

  function contains(sum) {
    let lo = 0;
    let hi = sums.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (sums[mid] < sum) lo = mid + 1;
      else hi = mid;
    }
    return lo < sums.length && sums[lo] === sum;
  }

  const hits = new Map();
  let outerPairs = 0;
  let binarySearches = 0;
  for (let d = H + 1; cube(d) < maxSum; d++) {
    for (let a = 1; cube(a) + cube(d) <= maxSum; a++) {
      outerPairs++;
      const sum = cube(a) + cube(d);
      const residue = sum & mask;
      if ((bits[residue >>> 5] & (1 << (residue & 31))) === 0) continue;
      binarySearches++;
      if (!contains(sum)) continue;
      if (!hits.has(sum)) hits.set(sum, []);
      hits.get(sum).push([a, d]);
    }
  }

  const quartets = [];
  const byKey = new Map();
  let hookPairs = 0;
  let plusPairs = 0;
  visitMiddles((s, t, sum) => {
    for (const [a, d] of hits.get(sum) || []) {
      if (a >= s) continue;
      const quartet = [a, s, t, d];
      quartets.push(quartet);
      for (const [key, shared] of [["a/" + a, 1], ["e/" + d + "/" + s, 2], ["e/" + d + "/" + t, 2]]) {
        if (!byKey.has(key)) byKey.set(key, []);
        const previous = byKey.get(key);
        for (const other of previous) {
          if (new Set(other.concat(quartet)).size !== 8 - shared) continue;
          if (shared === 1) plusPairs++;
          else hookPairs++;
        }
        previous.push(quartet);
      }
    }
  });
  quartets.sort((x, y) => x[2] - y[2] || x[1] - y[1] || x[0] - y[0] || x[3] - y[3]);
  return { H, T, middlePairs, outerPairs, binarySearches, hookPairs, plusPairs, quartets };
}

const result = enumerateSumIntersection();
const { quartets, ...counts } = result;
if (process.argv.includes("--quartets")) {
  process.stdout.write("a,s,t,d\n" + quartets.map(q => q.join(",")).join("\n") + "\n");
} else {
  process.stdout.write(JSON.stringify({ ...counts, quartetCount: quartets.length,
    firstQuartet: quartets[0], lastQuartet: quartets.at(-1) }, null, 2) + "\n");
}
