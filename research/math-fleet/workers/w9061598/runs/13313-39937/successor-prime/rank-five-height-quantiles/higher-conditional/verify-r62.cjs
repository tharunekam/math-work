"use strict";
const assert = require("node:assert/strict");
const {data, checkPairs, checkBinary, checkThree} = require("./r62-frontier-checks.cjs");
const {terminal} = require("./r62-terminal-checks.cjs");

const frontier = data();
const pairs = checkPairs(frontier.paired);
const binary = checkBinary(frontier.binary);
const triples = checkThree(frontier.rows);
terminal(frontier);
const count = (rows, f) => rows.reduce((a, x) => a + f(x), 0);
const stats = {
  inputProfiles: frontier.result.front,
  shortProfiles: frontier.rows.length,
  pairedCases: pairs.length,
  fixedProfiles: count(pairs, x => x.fixed),
  variableProfiles: count(pairs, x => x.variable),
  threeSpareCases: triples.length,
  binaryCases: binary.length,
  strictSkips: binary.filter(x => x.skip === "strict").length,
  affineSkips: binary.filter(x => x.skip === "affine strict").length,
  binaryTests: binary.filter(x => !x.skip).length,
  rootThresholds: count(binary, x => x.roots ?? 0),
  inProgression: count(binary, x => x.inProgression ?? 0)
};
assert.deepEqual(Object.values(stats), [5207, 1862, 212, 19504, 14416, 9, 715, 162, 29, 524, 316692181, 0]);
console.log("E1052_SUPPORT_45_R_LT_2_POW_62", JSON.stringify(stats));
