"use strict";

// Usage: node find-free-tail.js alternative-prefix75.json [target [nodeBudget]]
// The guide orders trials. All nine tails and all output signs are free.
function search(config, target = config.goal, budget = config.node_budget) {
  const first = config.fixed_through + 1;
  if (target < first || target > 136 || 2 * first <= target) {
    throw Error("Target outside the linear tail range");
  }
  let state = config.seed >>> 0;
  function randomWord() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return state >>>= 0;
  }

  const allWeights = Array.from({length: 9}, (_, i) => i + 1);
  const guide = allWeights.map(w => {
    let word = config.prefix[w - 1];
    if (word.length !== Math.floor((first - 1) / w)) throw Error("Short prefix");
    while (word.length < Math.floor(136 / w)) {
      word += config.guide[w - 1][word.length] || ((randomWord() & 1) ? "+" : "-");
    }
    if (!/^[+-]+$/.test(word)) throw Error("Invalid sign");
    return word;
  });

  // Each unknown raw sign occurs linearly, since two unknowns have combined
  // weighted degree at least 2*first. Its column is an omitted-factor product.
  function polynomial(rows, through, knownThrough, omit) {
    let a = Array(through + 1).fill(0);
    a[0] = 1;
    for (const w of allWeights) {
      if (w === omit) continue;
      const b = a.slice();
      for (let d = w; d <= Math.min(through, knownThrough); d += w) {
        const sign = rows[w - 1][d / w - 1] === "+" ? 1 : -1;
        for (let n = d; n <= through; n++) b[n] += sign * a[n - d];
      }
      a = b;
    }
    return a;
  }
  const base = polynomial(guide, target, first - 1, 0);
  if (base.slice(0, first).some(c => Math.abs(c) > 1)) throw Error("Nonflat prefix");
  const cofactors = allWeights.map(w => polynomial(guide, target - first, first - 1, w));
  const capacity = Array.from({length: target + 2}, () => new Int32Array(target + 1));
  const actions = Array(target + 1);
  for (let d = target; d >= first; d--) {
    const weights = allWeights.filter(w => d % w === 0);
    capacity[d].set(capacity[d + 1]);
    for (const w of weights) {
      for (let n = d; n <= target; n++) capacity[d][n] += Math.abs(cofactors[w - 1][n - d]);
    }
    const options = [];
    for (let mask = 0; mask < (1 << weights.length); mask++) {
      const delta = new Int32Array(target - d + 1);
      let changes = 0;
      weights.forEach((w, j) => {
        const plus = Boolean(mask & (1 << j));
        if (plus !== (guide[w - 1][d / w - 1] === "+")) changes++;
        for (let n = d; n <= target; n++) {
          delta[n - d] += (plus ? 1 : -1) * cofactors[w - 1][n - d];
        }
      });
      options.push({mask, delta, order: 1.4 * changes + randomWord() / 4294967296});
    }
    options.sort((a, b) => a.order - b.order);
    actions[d] = {weights, options};
  }
  const chosen = Array(target + 1);
  let nodes = 0;
  function visit(d) {
    if (++nodes > budget) return false;
    if (d > target) return true;
    for (const option of actions[d].options) {
      const {mask, delta} = option;
      if (Math.abs(base[d] + delta[0]) > 1) continue;
      let possible = true;
      for (let n = d + 1; n <= target; n++) {
        if (Math.abs(base[n] + delta[n - d]) > capacity[d + 1][n] + 1) {
          possible = false;
          break;
        }
      }
      if (!possible) continue;
      chosen[d] = mask;
      for (let n = d + 1; n <= target; n++) base[n] += delta[n - d];
      if (visit(d + 1)) return true;
      for (let n = d + 1; n <= target; n++) base[n] -= delta[n - d];
      if (nodes > budget) return false;
    }
    return false;
  }
  if (!visit(first)) return {status: nodes > budget ? "budget" : "exhausted", nodes};

  const rows = guide.map(word => word.split(""));
  for (let d = first; d <= target; d++) {
    actions[d].weights.forEach((w, j) => {
      rows[w - 1][d / w - 1] = chosen[d] & (1 << j) ? "+" : "-";
    });
  }
  const words = rows.map((row, i) => row.slice(0, Math.floor(target / (i + 1))).join(""));

  // Independent exact convolution uses only the returned words.
  let a = Array(target + 1).fill(0n);
  a[0] = 1n;
  for (const w of allWeights) {
    const b = a.slice();
    for (let j = 1; w*j <= target; j++) {
      const sign = words[w - 1][j - 1] === "+" ? 1n : -1n;
      for (let n = w*j; n <= target; n++) b[n] += sign * a[n - w*j];
    }
    a = b;
  }
  if (a.some(coef => coef < -1n || coef > 1n)) throw Error("Independent product failed");
  return {status: "witness", unshifted_through: target, shifted_through: target + 9,
    nodes, rows: words, product: a.map(Number)};
}
if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const config = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const target = Number(process.argv[3] || config.goal);
  const budget = Number(process.argv[4] || config.node_budget);
  console.log(JSON.stringify(search(config, target, budget), null, 2));
}
