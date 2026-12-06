"use strict";

const fs = require("node:fs");
const affine = require("./affine-tail.js");
const exact = require("./exact-prefix.js");

const seed = JSON.parse(fs.readFileSync(process.argv[2] || "seed123-signs.json", "utf8"));
const rows = seed.rows.map(word => [1, ...Array.from(word, c => c === "+" ? 1 : -1)]);
const intermediate = affine.extend(rows, 110, 129, {nodeLimit: 300000, randomSeed: 2});
if (!intermediate.solved) throw Error("Degree-129 construction failed");
if (!exact.certify(intermediate.rows, 129).flat) throw Error("Degree-129 replay failed");
const final = affine.extend(intermediate.rows, 118, 131, {nodeLimit: 150000, randomSeed: 17});
if (!final.solved) throw Error("Degree-131 construction failed");
const checked = exact.certify(final.rows, 131);
if (!checked.flat) throw Error("Degree-131 replay failed");
const counts = {minus: 0, zero: 0, plus: 0};
for (const value of checked.coefficients) {
  if (value === "-1") counts.minus++;
  else if (value === "0") counts.zero++;
  else counts.plus++;
}
console.log(JSON.stringify({
  unshifted_through: 131,
  official_shifted_through: 140,
  counts,
  rows: final.rows.map(row => row.slice(1).map(sign => sign === 1 ? "+" : "-").join("")),
  intermediate_nodes: intermediate.nodes,
  final_nodes: final.nodes
}, null, 2));
