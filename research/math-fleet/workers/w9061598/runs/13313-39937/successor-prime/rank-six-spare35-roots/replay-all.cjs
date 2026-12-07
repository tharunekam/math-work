"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {rootFilter, exactFloorRoot, checkRootProduct} = require("./filter.cjs");
const inputs = JSON.parse(fs.readFileSync(path.join(__dirname, "../rank-six-spare35-geometry.json"), "utf8"));
const C = (2n**3328n + 1n) / ((2n**256n + 1n) * 13313n * 39937n);
const full = process.argv.includes("--full");
const requireComplete = process.argv.includes("--complete");
const filter = full ? rootFilter(C) : null;
const missing = [];
const totals = {products:0, Hcount:0, direct:0, possibleRoots:0, masked:0, exact:0, congruent:0, hits:0};
for (const [i, tip] of inputs.newProducts.entries()) {
  const file = path.join(__dirname, "product-" + String(i).padStart(3, "0") + ".json");
  if (!fs.existsSync(file)) { missing.push(i); continue; }
  const row = JSON.parse(fs.readFileSync(file, "utf8"));
  assert.equal(row.tip, tip);
  assert.equal(row.masked + row.exact, row.possibleRoots);
  assert.ok(row.congruent <= row.exact && row.direct <= row.Hcount);
  for (const k of ["Hcount","direct","possibleRoots","masked","exact","congruent"]) {
    assert.ok(Number.isSafeInteger(row[k]) && row[k] >= 0);
    totals[k] += row[k];
  }
  totals.products++;
  totals.hits += row.hits.length;
  if (full) assert.deepEqual(checkRootProduct(tip, C, filter, exactFloorRoot), row);
}
if (requireComplete) assert.equal(missing.length, 0);
console.log(JSON.stringify({expected:inputs.newProducts.length, totals, missing}, null, 2));
