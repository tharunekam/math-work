"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { fastEnumerateHalf } = require("../../enumerate-free-halves.cjs");
const { makeFastMatcher } = require("../../pair-cover/all-rank-prefix-matching.cjs");
const { makeCoreSearch } = require("./build-and-index.cjs");

const cap = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,19,20,20,21,22,22,23,23,24,24,25,25,26,26,27];
const checkPrefix = makeFastMatcher();
const expected = require("./rank21-and-rank22-coverage.json").ranks;
for (const record of expected) {
  const {left_rank: rank, opposite_limit: limit} = record;
  const lines = fs.readFileSync(path.join(__dirname, "minimal-cores-" + limit + ".jsonl"), "utf8").trimEnd().split("\n");
  const index = makeCoreSearch(lines.map(line => JSON.parse(line)));
  const counts = {admissible: 0, direct: 0, hereditary: 0, both: 0};
  const result = fastEnumerateHalf(45, rank, cap, word => {
    counts.admissible++;
    const hereditary = index.find(word);
    const direct = checkPrefix(word, limit) >= 0;
    if (hereditary) counts.hereditary++;
    if (direct) counts.direct++;
    if (hereditary && direct) counts.both++;
  });
  const additional = counts.hereditary - counts.both;
  assert.equal(result.count, record.admissible);
  assert.equal(counts.admissible, record.admissible);
  assert.equal(counts.hereditary, record.covered_by_new_hereditary);
  assert.equal(counts.direct, record.covered_by_direct_prefix || record.prior_direct_prefix);
  assert.equal(counts.both, record.overlapping);
  assert.equal(additional, record.additional);
  assert.equal(counts.direct + additional, record.union);
  console.log(JSON.stringify({rank, limit, ...counts, additional, union: counts.direct + additional}));
}
