"use strict";

// node frozen-raw-search.js finite131.json [held degree] [target degree]
// For B < n < 2(B+1), at most one sign whose weight exceeds B
// can contribute to a term of degree n.  This makes the system affine.
const fs = require("node:fs");

function signRows(words, degree) {
  if (words.length !== 9) throw Error("expected nine sign words");
  return words.map((word, index) => {
    const count = Math.floor(degree / (index + 1));
    if (!/^[+-]*$/.test(word) || word.length < count) {
      throw Error("input does not cover the held prefix");
    }
    return [1, ...Array.from(word.slice(0, count), c => c === "+" ? 1 : -1)];
  });
}

function product(rows, degree, omit = -1) {
  let result = Array(degree + 1).fill(0);
  result[0] = 1;
  for (const [index, row] of rows.entries()) {
    if (index === omit) continue;
    const next = Array(degree + 1).fill(0);
    for (const [j, sign] of row.entries()) {
      const weight = (index + 1) * j;
      for (let n = weight; n <= degree; ++n)
        next[n] += sign * result[n - weight];
    }
    result = next;
  }
  return result;
}

function solve(words, held, target) {
  if (!(Number.isSafeInteger(held) && Number.isSafeInteger(target) &&
        1 <= held && held < target && target < 2 * (held + 1) && target <= 200)) {
    throw Error("unsupported affine interval");
  }
  const rows = signRows(words, held);
  const coefficients = product(rows, target);
  if (coefficients.slice(0, held + 1).some(x => Math.abs(x) > 1))
    throw Error("input is already non-flat");
  const cofactors = rows.map((_, index) => product(rows, target, index));

  // Replacing every sign by +1 preserves the product modulo two.
  const partitions = Array(target + 1).fill(0);
  partitions[0] = 1;
  for (let weight = 1; weight <= 9; ++weight)
    for (let n = weight; n <= target; ++n)
      partitions[n] += partitions[n - weight];
  if (partitions.some(x => !Number.isSafeInteger(4 * x)))
    throw Error("increase arithmetic precision");
  const parity = partitions.map(x => x % 2);
  const branches = Array(target + 1);
  const remaining = Array.from({length: target + 2},
    () => Array(target + 1).fill(0));

  for (let d = target; d > held; --d) {
    const active = Array.from({length: 9}, (_, i) => i).filter(i => d % (i + 1) === 0);
    for (let n = d; n <= target; ++n) {
      remaining[d][n] = remaining[d + 1][n];
      for (const i of active) remaining[d][n] += Math.abs(cofactors[i][n - d]);
    }
    branches[d] = [];
    for (let mask = 0; mask < 2 ** active.length; ++mask) {
      const delta = Array(target - d + 1).fill(0);
      for (const [j, i] of active.entries()) {
        const sign = (mask >> j) & 1 ? -1 : 1;
        for (let t = 0; t < delta.length; ++t) delta[t] += sign * cofactors[i][t];
      }
      branches[d].push(delta);
    }
  }

  let visited = 0;
  function extend(d) {
    ++visited;
    for (const delta of branches[d]) {
      if (Math.abs(coefficients[d] + delta[0]) > parity[d]) continue;
      if (d === target) return true;
      let possible = true;
      for (let n = d + 1; n <= target; ++n) {
        const known = coefficients[n] + delta[n - d];
        if (Math.abs(known) > parity[n] + remaining[d + 1][n]) {
          possible = false;
          break;
        }
      }
      if (!possible) continue;
      for (let n = d + 1; n <= target; ++n) coefficients[n] += delta[n - d];
      const found = extend(d + 1);
      for (let n = d + 1; n <= target; ++n) coefficients[n] -= delta[n - d];
      if (found) return true;
    }
    return false;
  }
  const exists = extend(held + 1);
  return {held, target, visited, exists};
}

module.exports = {solve,signRows,product};
if (require.main === module) {
  const seed = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const held = Number(process.argv[3] || 75);
  const target = Number(process.argv[4] || 132);
  console.log(JSON.stringify(solve(seed.rows, held, target)));
}
