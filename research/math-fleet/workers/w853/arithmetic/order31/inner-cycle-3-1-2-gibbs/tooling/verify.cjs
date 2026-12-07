"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const inputs = {...require("./stock-inputs.json"),
  "energy-dual-check.js": fs.readFileSync(path.join(__dirname, "energy-dual-check.js"), "utf8")};
const stock = require("./loader")(inputs);
const checker = stock.get("./energy-dual-check");
const certificates = require("./witnesses.json");
const energy = stock.get("./prefix-minimum-energy").minimumEnergy;
const factorial = [1n];
for (let k = 1; k <= 31; k++) factorial.push(factorial[k - 1] * BigInt(k));
function audit(z) {
  const r = checker.check(z.witness);
  assert.deepEqual(r, z.receipt);
  if (process.argv.includes("--regenerate")) {
    const {fitAndCertify} = require("./fit-price.cjs");
    const fresh = fitAndCertify(stock, checker, require("./energy-dual").assign, 32, z.witness.prefix, 35);
    assert.deepEqual(fresh.witness, z.witness);
    assert.deepEqual(fresh.receipt, z.receipt);
  }
  return r;
}
assert.deepEqual(certificates.first13.witness.prefix, [13]);
assert.equal(audit(certificates.first13).lower_hundred_millionths, "5967566");
const records = new Map(certificates.first12.map(z => [z.witness.prefix.join(","), z]));
assert.equal(records.size, 19);
let high = 0, dual = 0, total = 0n;
function walk(p) {
  const record = records.get(p.join(","));
  const f = Array(32).fill(0);
  p.forEach((d, i) => f[d] = i + 1);
  if (record) {
    audit(record);
    dual++;
  } else if (energy(f) >= 186) {
    high++;
  } else {
    assert(p.length < 3, "uncovered low-energy third label");
    for (let d = 1; d <= 31; d++) if (!p.includes(d)) walk(p.concat(d));
    return;
  }
  total += factorial[31 - p.length];
}
walk([12]);
assert.equal(high, 67);
assert.equal(dual, 19);
assert.equal(total, factorial[30]);
for (const z of certificates.twoDistanceExamples) audit(z);
console.log(JSON.stringify({n:32, threshold:186, first13Duals:1, first12Duals:dual,
  first12HighEnergy:high, first12Strict:String(total), separatePairExamples:certificates.twoDistanceExamples.length}));
