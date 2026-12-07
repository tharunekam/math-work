"use strict";
const assert = require("node:assert/strict");
const expected = require("./expected.json");
const {run} = require("./occupation.js");
const actual = run();
assert.deepEqual(actual, expected);
for (const row of actual) {
  console.log("Verified width " + row.width + ", D = " + row.denominator + ", C = " + row.upper1.intervalConstant);
}
