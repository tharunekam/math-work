"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { fastEnumerateHalf } = require("../../../enumerate-free-halves.cjs");
const { makeFastMatcher } = require("../../../pair-cover/all-rank-prefix-matching.cjs");
const { makeCoreSearch } = require("../build-and-index.cjs");
const { translatedFamilies, translatedWitness } = require("./translated-families.cjs");
const { constrainedPrefixes, positiveFamilies } = require("./constrained-prefixes.cjs");
const { makeMovingWindow } = require("./moving-window.cjs");
const expected = require("./coverage.json");
const capacities = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,19,20,20,21,22,22,23,23,24,24,25,25,26,26,27];

function readCatalogue(limit) {
  const name = path.join(__dirname, "..", "minimal-cores-" + limit + ".jsonl");
  return fs.readFileSync(name, "utf8").trim().split("\n").map(line => JSON.parse(line));
}

const rank = Number(process.argv[2]);
assert([21,22].includes(rank), "usage: node replay-coverage.cjs 21|22");
const goal = 40-rank;
const catalogues = Object.fromEntries([17,18,19].map(limit => [limit,readCatalogue(limit)]));
const indices = Object.fromEntries([17,18,19].map(limit => [limit,makeCoreSearch(catalogues[limit])]));
const direct = makeFastMatcher();
const translated = translatedFamilies(catalogues,capacities,goal,makeCoreSearch);
const positive = positiveFamilies(catalogues,goal,makeCoreSearch);
const boundary = constrainedPrefixes(Math.max(...positive.map(family => family.shift)));
const split = makeMovingWindow(5,direct,indices);
const counts = {admissible:0,previous:0,translated:0,conditioned:0,split:0};
const result = fastEnumerateHalf(45,rank,capacities,word => {
  counts.admissible++;
  if (indices[goal].find(word) || direct(word,goal)>=0) {
    counts.previous++;
    return;
  }
  if (translatedWitness(translated,word)) {
    counts.translated++;
    return;
  }
  for (const family of positive) {
    if (family.index.find(word) && family.limit+boundary(word,family.shift)<=goal) {
      counts.conditioned++;
      return;
    }
  }
  if (split.prove(word,goal)) counts.split++;
});
const reference = expected.by_rank[rank];
for (const [key,value] of Object.entries(reference)) {
  if (key in counts && value !== null) assert.equal(counts[key],value,key);
}
console.log(JSON.stringify({rank,goal,enumeration:result,counts},null,2));
