"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const targets = [
  ["A", (13313n ** 64n + 1n) / 2n],
  ["B", (39937n ** 64n + 1n) / 2n],
  ["C", (2n ** 3328n + 1n) / ((2n ** 256n + 1n) * 13313n * 39937n)]
];
const receipt = JSON.parse(fs.readFileSync(path.join(__dirname, "second-generation-bounds.json"), "utf8"));
for (const [i, [layer, N]] of targets.entries()) {
  const row = receipt[i];
  assert.equal(row.layer, layer);
  for (let m = 2; m <= row.m; ++m) {
    const M = 2n ** BigInt(m), least = M - N % M;
    assert.equal(least * (M - 2n) > 2n * N, m === row.m);
    if (m === row.m) {
      assert.equal(least.toString(), row.residue);
      assert.equal((least * (M - 2n) - 2n * N).toString(), row.excess);
    }
  }
  console.log(layer, "valuation upper bound", row.m - 1);
}
for (const [remaining, expected] of [[185,2636],[162,2613],[169,2620]]) {
  assert.equal(remaining + receipt.reduce((a,r) => a + r.upper, 0), expected);
  assert.ok(expected < 3329);
}
console.log("All three rank-five boundary cases contradict a + 1 >= 3329.");
