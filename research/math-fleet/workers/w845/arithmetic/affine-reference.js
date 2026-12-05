"use strict";

function checkSmallCases(exact, affine) {
  let compared = 0;
  for (let count = 1; count <= 3; count++) {
    for (let first = 2; first <= 5; first++) {
      const horizon = 2 * first - 1;
      const variables = [];
      for (let k = 1; k <= count; k++) {
        for (let j = 1; k * j <= horizon; j++) variables.push([k, j]);
      }
      const prefixes = new Map();
      for (let mask = 0; mask < 2 ** variables.length; mask++) {
        const rows = Array.from({ length: count }, (_, k) =>
          Array(Math.floor(horizon / (k + 1)) + 1).fill(1));
        variables.forEach(([k, j], i) => { rows[k - 1][j] = mask & (1 << i) ? -1 : 1; });
        const coefficients = exact.product(rows, horizon);
        if (coefficients.slice(0, first).some(c => c < -1n || c > 1n)) continue;
        const prefix = rows.map((row, k) => row.slice(0, Math.floor((first - 1) / (k + 1)) + 1));
        const key = JSON.stringify(prefix);
        if (!prefixes.has(key)) prefixes.set(key, { rows: prefix, exists: false });
        if (coefficients.every(c => c >= -1n && c <= 1n)) prefixes.get(key).exists = true;
      }
      for (const record of prefixes.values()) {
        const result = affine.extend(record.rows, first, horizon, { nodeLimit: 1000000 });
        if (result.solved !== record.exists || (!result.solved && !result.exhaustive)) {
          throw new Error("Exhaustive reference mismatch");
        }
        if (!exact.certify(result.rows, result.attained).flat) {
          throw new Error("Search prefix failed exact convolution");
        }
        compared++;
      }
    }
  }
  return { exhaustive_prefix_comparisons: compared, passed: true };
}

if (typeof module !== "undefined") module.exports = { checkSmallCases };
if (typeof require !== "undefined" && require.main === module) {
  process.stdout.write(JSON.stringify(checkSmallCases(
    require("./exact-prefix.js"), require("./affine-tail.js"))) + "\n");
}
