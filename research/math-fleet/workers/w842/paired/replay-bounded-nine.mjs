import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { attainablePalettes, triangle, verifyGraph } from "./bounded-nine-model.mjs";

function exceptionalPairs() {
  const attained = attainablePalettes();
  const required = new Set();
  for (let internal = 130; internal <= triangle(123); internal++) {
    if (attained.has(internal)) continue;
    required.add([130, internal + 1].join(","));
    required.add([131, internal + 2].join(","));
  }
  assert.equal(required.size, 2610);
  return required;
}

const required = exceptionalPairs();
const data = readFileSync(new URL("./bounded-nine-witnesses.csv", import.meta.url), "utf8").trimEnd().split("\n");
assert.equal(data.shift(), "target,total,a,b,d,modes_base3");
const totals = { graphs: 0, edges: 0, patterns: 0, maxOrder: 0 };
for (const line of data) {
  const row = line.split(",").map(Number);
  assert.equal(row.length, 6);
  assert.ok(row.every(value => Number.isSafeInteger(value) && value >= 0));
  const [target, total] = row;
  assert.ok(required.delete([target, total].join(",")), "unexpected or duplicate certificate");
  const check = verifyGraph([target], ...row.slice(1));
  totals.graphs++;
  totals.edges += check.edges;
  totals.patterns += check.patterns;
  totals.maxOrder = Math.max(totals.maxOrder, check.order);
}
assert.equal(required.size, 0);
assert.deepEqual(totals, { graphs: 2610, edges: 11427481, patterns: 4054743, maxOrder: 176 });
console.log(JSON.stringify(totals));
