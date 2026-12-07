"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { scanUnknownRootPair } = require("./replay-wide-rank-five.cjs");
const read = file => JSON.parse(fs.readFileSync(path.join(__dirname, file), "utf8"));
const replay = process.argv.includes("--full");
const old = read("wide-tail-2p52.json");
const segments = [];
for (let index = 0; index < 32; index++) {
  const suffix = String(index).padStart(2, "0");
  const { index: recordedIndex, ...row } = read("final-pair-ranges/segment-" + suffix + ".json");
  assert.equal(recordedIndex, index);
  segments.push(row);
}

const expressions = [
  { multiplier: 4, end: 2 ** 52, rows: [...old.blocks, ...segments.slice(0, 24)] },
  { multiplier: 16, end: 2 ** 50, rows: segments.slice(24) }
];
for (const { multiplier, end, rows } of expressions) {
  let previous = 2 ** 48;
  let previousLast = null;
  let indices = 0, divisions = 0;
  for (const row of rows) {
    assert.equal(row.multiplier, multiplier);
    assert.equal(row.low, previous + 1);
    assert.ok(Number.isSafeInteger(row.high) && row.high >= row.low);
    const first = (BigInt(row.low) - 13313n + 39935n) / 39936n;
    const last = (BigInt(row.high) - 13313n) / 39936n;
    assert.equal(BigInt(row.firstK), first);
    assert.equal(BigInt(row.lastK), last);
    if (previousLast !== null) assert.equal(first, previousLast + 1n);
    assert.equal(BigInt(row.count), last - first + 1n);
    assert.ok(Number.isSafeInteger(row.survivors) && row.survivors > 0 && row.survivors <= row.count);
    assert.equal(row.smallPrimePreSieve, 50000);
    assert.deepEqual(row.divisors, []);
    if (replay) assert.deepEqual(scanUnknownRootPair(multiplier, row.low, row.high, 50000), row);
    indices += row.count;
    divisions += row.survivors;
    previous = row.high;
    previousLast = last;
  }
  assert.equal(previous, end);
  assert.ok(Number.isSafeInteger(indices) && Number.isSafeInteger(divisions));
  console.log(JSON.stringify({multiplier, lowerExclusive: 2 ** 48, upperInclusive: end, indices, divisions}));
}
