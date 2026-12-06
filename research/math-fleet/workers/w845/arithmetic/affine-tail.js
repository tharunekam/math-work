"use strict";

// Exact integer search on a tail shorter than its starting degree.
function extend(seed, first, horizon, options = {}) {
  const count = seed.length;
  if (first < 1 || horizon >= 2 * first || horizon < first) {
    throw new Error("The affine tail requires first <= horizon < 2 * first");
  }
  const unsigned = Array(horizon + 1).fill(0n);
  unsigned[0] = 1n;
  for (let k = 1; k <= count; k++) {
    for (let d = k; d <= horizon; d++) unsigned[d] += unsigned[d - k];
  }
  if (unsigned.some(value => value > BigInt(Number.MAX_SAFE_INTEGER))) {
    throw new Error("Integer coefficients exceed the certified numeric range");
  }

  function truncatedProduct(omit, limit) {
    let out = Array(limit + 1).fill(0);
    out[0] = 1;
    for (let k = 1; k <= count; k++) {
      if (k === omit) continue;
      const next = Array(limit + 1).fill(0);
      for (let j = 0; k * j < first && k * j <= limit; j++) {
        if (seed[k - 1][j] !== 1 && seed[k - 1][j] !== -1) {
          throw new Error("Missing fixed sign in row " + k);
        }
        for (let d = k * j; d <= limit; d++) {
          next[d] += seed[k - 1][j] * out[d - k * j];
        }
      }
      out = next;
    }
    return out;
  }

  const residual = truncatedProduct(0, horizon);
  if (residual.slice(0, first).some(c => Math.abs(c) > 1)) {
    throw new Error("The fixed prefix is not flat");
  }
  const cofactors = Array.from({ length: count }, (_, k) =>
    truncatedProduct(k + 1, horizon - first));
  const layers = Array.from({ length: horizon + 1 }, (_, d) =>
    Array.from({ length: count }, (_, k) => k + 1).filter(k => d % k === 0));
  // An explicit seed selects reproducible degree-wise mask order.
  // With no seed, the existing capacity-based heuristic remains in use.
  const masksByDegree = layers.map(fresh =>
    Array.from({ length: 2 ** fresh.length }, (_, bits) => bits));
  let randomState = options.randomSeed >>> 0;
  if (options.randomSeed !== undefined && options.randomSeed !== 0) {
    for (let d = horizon; d >= first; d--) {
      const masks = masksByDegree[d];
      for (let j = masks.length - 1; j > 0; j--) {
        randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
        const index = Math.floor(randomState / 4294967296 * (j + 1));
        [masks[j], masks[index]] = [masks[index], masks[j]];
      }
    }
  }
  const capacity = Array.from({ length: horizon + 2 }, () => Array(horizon + 1).fill(0));
  for (let d = horizon; d >= first; d--) {
    capacity[d] = capacity[d + 1].slice();
    for (const k of layers[d]) {
      for (let m = d; m <= horizon; m++) capacity[d][m] += Math.abs(cofactors[k - 1][m - d]);
    }
  }
  const rows = seed.map((row, k) => Array.from(
    { length: Math.floor(horizon / (k + 1)) + 1 },
    (_, j) => (k + 1) * j < first ? row[j] : 0));
  const nodeLimit = options.nodeLimit || 1000000;
  let nodes = 0;
  let exhausted = true;
  let maximum = first - 1;
  let best = rows.map(row => row.slice());
  const rejectedByDegree = {};

  function visit(d) {
    if (d > maximum) {
      maximum = d - 1;
      best = rows.map(row => row.slice());
    }
    if (d > horizon) return true;
    if (++nodes > nodeLimit) {
      exhausted = false;
      return false;
    }
    const fresh = layers[d];
    const choices = [];
    for (const bits of masksByDegree[d]) {
      const signs = fresh.map((_, i) => (bits & (1 << i)) ? -1 : 1);
      const value = residual[d] + signs.reduce((a, b) => a + b, 0);
      if (Math.abs(value) > 1) continue;
      const delta = Array(horizon - d + 1).fill(0);
      for (let i = 0; i < fresh.length; i++) {
        const cofactor = cofactors[fresh[i] - 1];
        for (let m = d; m <= horizon; m++) delta[m - d] += signs[i] * cofactor[m - d];
      }
      let score = 0;
      let feasible = true;
      for (let m = d + 1; m <= horizon; m++) {
        const value = Math.abs(residual[m] + delta[m - d]);
        if (value > capacity[d + 1][m] + 1) {
          feasible = false;
          break;
        }
        if (m <= d + 12) score += value / (m - d);
      }
      if (feasible) {
        const changes = signs.filter((s, i) => seed[fresh[i] - 1][d / fresh[i]] !== s).length;
        choices.push({ signs, delta, score: score + (options.preferSeed ? 1000 * changes : 0) });
      }
    }
    if (options.randomSeed === undefined) choices.sort((a, b) => a.score - b.score);
    for (const choice of choices) {
      for (let i = 0; i < fresh.length; i++) rows[fresh[i] - 1][d / fresh[i]] = choice.signs[i];
      for (let m = d; m <= horizon; m++) residual[m] += choice.delta[m - d];
      const solved = visit(d + 1);
      for (let m = d; m <= horizon; m++) residual[m] -= choice.delta[m - d];
      if (solved) return true;
      if (!exhausted) return false;
    }
    for (const k of fresh) rows[k - 1][d / k] = 0;
    rejectedByDegree[d] = (rejectedByDegree[d] || 0) + 1;
    return false;
  }

  const solved = visit(first);
  const attained = solved ? horizon : maximum;
  const trimmed = best.map((row, k) => row.slice(0, Math.floor(attained / (k + 1)) + 1));
  return { solved, exhaustive: exhausted && !solved, nodes, first, horizon, attained,
    rows: trimmed, rejected_by_degree: rejectedByDegree };
}

if (typeof module !== "undefined") module.exports = { extend };
if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const seed = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const result = extend(seed.rows, Number(process.argv[3]), Number(process.argv[4]),
    { nodeLimit: Number(process.argv[5]) || 1000000, preferSeed: process.argv.includes("--prefer-seed") });
  const exact = require("./exact-prefix.js").certify(result.rows, result.attained);
  if (!exact.flat) throw new Error("Exact replay rejected the search witness");
  process.stdout.write(JSON.stringify({ ...result, exact_replay: true }, null, 2) + "\n");
}
