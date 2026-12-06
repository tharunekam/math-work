"use strict";

// node verify-row-catalogue.js catalogue120.json
function verifyCatalogue(input) {
  const cut = input.fixed_through;
  const target = input.target;
  const rows = input.rows_by_weight;
  if (target !== 136 || cut <= target / 2 || cut >= target || rows.length !== 9) {
    throw Error("unsupported target or cutoff");
  }
  for (const [i, choices] of rows.entries()) {
    if (!choices.length || new Set(choices).size !== choices.length ||
        choices.some(word => word.length !== Math.floor(cut / (i + 1)) || !/^[+-]+$/.test(word))) {
      throw Error("invalid row catalogue");
    }
  }
  const unsigned = new Int32Array(target + 1);
  unsigned[0] = 1;
  for (let w = 1; w <= 9; w++) {
    for (let n = w; n <= target; n++) unsigned[n] += unsigned[n - w];
  }
  if (unsigned[target] !== 26508817) throw Error("unsigned magnitude check failed");

  // G is the unsigned product. Reversing a sign at weighted degree d changes
  // the product modulo 4 by -2 x^d (1-x^w)G. All cross terms vanish modulo 4.
  const zeroPositions = [];
  let required = 0n;
  for (let n = 1; n <= cut; n++) {
    if (unsigned[n] % 2 === 0) {
      if (unsigned[n] % 4 === 2) required |= 1n << BigInt(zeroPositions.length);
      zeroPositions.push(n);
    }
  }
  const hashes = rows.map((choices, i) => {
    const w = i + 1;
    return choices.map(word => {
      let hash = 0n;
      for (const [k, n] of zeroPositions.entries()) {
        let value = 0;
        for (let d = w; d <= n; d += w) {
          if (word[d / w - 1] === "-") {
            value ^= (unsigned[n - d] - (n >= d + w ? unsigned[n - d - w] : 0)) & 1;
          }
        }
        if (value) hash |= 1n << BigInt(k);
      }
      return hash;
    });
  });

  const weights = Array.from({length: 9}, (_, i) => i);
  const size = indices => indices.reduce((v, j) => v * rows[j].length, 1);
  const total = size(weights);
  if (!Number.isSafeInteger(total)) throw Error("unsafe catalogue dimension");
  let best = Infinity, left, right;
  for (let mask = 1; mask < 511; mask++) {
    const a = weights.filter(i => mask & (1 << i));
    const b = weights.filter(i => !(mask & (1 << i)));
    const score = Math.abs(Math.log(size(a)) - Math.log(size(b)));
    if (score < best) {
      best = score;
      [left, right] = size(a) <= size(b) ? [a, b] : [b, a];
    }
  }
  if (size(left) >= 2 ** 31) throw Error("catalogue index exceeds its representation");
  function enumerate(side, visit, depth = 0, mask = 0n, id = 0) {
    if (depth === side.length) return visit(mask, id);
    const j = side[depth];
    for (let i = 0; i < rows[j].length; i++) {
      enumerate(side, visit, depth + 1, mask ^ hashes[j][i], id * rows[j].length + i);
    }
  }
  function decode(side, id, words) {
    for (let j = side.length - 1; j >= 0; j--) {
      const w = side[j];
      words[w] = rows[w][id % rows[w].length];
      id = Math.floor(id / rows[w].length);
    }
  }
  function product(words, max, omit = 0) {
    let a = new Int32Array(max + 1);
    a[0] = 1;
    for (let w = 1; w <= 9; w++) {
      if (w === omit) continue;
      const b = a.slice();
      for (let d = w; d <= Math.min(cut, max); d += w) {
        const s = words[w - 1][d / w - 1] === "+" ? 1 : -1;
        for (let n = d; n <= max; n++) b[n] += s * a[n - d];
      }
      a = b;
    }
    return a;
  }

  let nodes = 0, flat = 0, joined = 0;
  function excludeTail(words, residual) {
    const first = cut + 1;
    const cof = weights.map(i => product(words, target - first, i + 1));
    const caps = Array.from({length: target + 2}, () => new Int32Array(target + 1));
    const actions = Array(target + 1);
    for (let d = target; d >= first; d--) {
      const active = weights.filter(i => d % (i + 1) === 0);
      caps[d].set(caps[d + 1]);
      for (const i of active) {
        for (let n = d; n <= target; n++) caps[d][n] += Math.abs(cof[i][n - d]);
      }
      actions[d] = [];
      for (let mask = 0; mask < (1 << active.length); mask++) {
        const delta = new Int32Array(target - d + 1);
        for (const [k, i] of active.entries()) {
          const sign = mask & (1 << k) ? 1 : -1;
          for (let n = d; n <= target; n++) delta[n - d] += sign * cof[i][n - d];
        }
        actions[d].push(delta);
      }
    }
    function visit(d) {
      nodes++;
      if (d > target) throw Error("a flat degree-136 extension exists");
      for (const delta of actions[d]) {
        if (Math.abs(residual[d] + delta[0]) > 1) continue;
        let possible = true;
        for (let n = d + 1; n <= target; n++) {
          if (Math.abs(residual[n] + delta[n - d]) > caps[d + 1][n] + (unsigned[n] & 1)) {
            possible = false;
            break;
          }
        }
        if (!possible) continue;
        for (let n = d + 1; n <= target; n++) residual[n] += delta[n - d];
        visit(d + 1);
        for (let n = d + 1; n <= target; n++) residual[n] -= delta[n - d];
      }
    }
    visit(first);
  }

  const head = new Map();
  const next = new Int32Array(size(left));
  enumerate(left, (mask, id) => {
    next[id] = head.has(mask) ? head.get(mask) : -1;
    head.set(mask, id);
  });
  enumerate(right, (mask, id) => {
    const first = head.get(required ^ mask);
    if (first === undefined) return;
    const words = Array(9);
    decode(right, id, words);
    for (let k = first; k >= 0; k = next[k]) {
      joined++;
      decode(left, k, words);
      const actual = product(words, target);
      if (!actual.subarray(0, cut + 1).every(c => Math.abs(c) <= 1)) continue;
      flat++;
      excludeTail(words, actual);
    }
  });
  return {cut, target, full_row_tuples: total, mod_four_matches: joined,
    flat_at_cut: flat, tail_nodes: nodes, flat_at_target: 0};
}

if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  console.log(JSON.stringify(verifyCatalogue(input), null, 2));
}
