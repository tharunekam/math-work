"use strict";

const assert = require("node:assert/strict");
const pureRows = require("./pure-power.json");
const allUnitRows = require("./all-odd-units.json");
const pure = require("./pure-power.js");
const allUnits = require("./all-odd-units.js");

const lastRank = process.argv[2] === undefined ? pureRows.length - 1 : Number(process.argv[2]);
if (!Number.isInteger(lastRank) || lastRank < 0 || lastRank >= pureRows.length) {
  throw new Error("The supplied maximum rank is outside the certified table.");
}
for (let rank = 0; rank <= lastRank; rank++) {
  assert.deepEqual(pure.run(rank), pureRows[rank]);
  if (rank < allUnitRows.length) {
    assert.deepEqual(allUnits.check(rank), allUnitRows[rank]);
  }
  console.log("Verified rank " + rank);
}
