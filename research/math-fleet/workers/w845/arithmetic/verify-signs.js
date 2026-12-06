"use strict";
const fs = require("node:fs");
const data = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const degree = data.unshifted_through;
if (!Number.isSafeInteger(degree) || degree < 1 || data.rows.length !== 9)
  throw Error("invalid horizon or row count");
let product = Array(degree + 1).fill(0n);
product[0] = 1n;
for (const [index, word] of data.rows.entries()) {
  const weight = index + 1;
  if (!/^[+-]*$/.test(word) || word.length !== Math.floor(degree / weight))
    throw Error("invalid sign word for row " + weight);
  const next = Array(degree + 1).fill(0n);
  const signs = [1n, ...Array.from(word, c => c === "+" ? 1n : -1n)];
  for (let j = 0; j < signs.length; ++j) {
    for (let n = weight * j; n <= degree; ++n)
      next[n] += signs[j] * product[n - weight * j];
  }
  product = next;
}
const counts = {minus: 0, zero: 0, plus: 0};
for (const [n, value] of product.entries()) {
  if (value === -1n) ++counts.minus;
  else if (value === 0n) ++counts.zero;
  else if (value === 1n) ++counts.plus;
  else throw Error("non-flat coefficient at degree " + n);
}
if (data.official_shifted_through !== degree + 9 ||
    Object.keys(counts).some(k => counts[k] !== data.counts[k]))
  throw Error("metadata mismatch");
console.log(JSON.stringify({unshifted_through: degree,
  official_shifted_through: degree + 9, counts}));
