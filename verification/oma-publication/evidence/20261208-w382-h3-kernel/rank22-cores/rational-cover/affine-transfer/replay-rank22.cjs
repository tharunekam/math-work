"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {verifyTransfers} = require("./verify-physical.cjs");
const summary = require("./rank22-result.json");
const original = require("../all-h3/result.json");
function rows(dir,name) {
  return fs.readFileSync(path.join(__dirname,dir,name),"utf8").trim().split("\n").map(line=>JSON.parse(line));
}
const source=[], witnesses=[];
for(let i=0;i<6;i++) source.push(...rows("../all-h3","page-"+i+".jsonl"));
for(let i=0;i<summary.files;i++) witnesses.push(...rows("rank22","page-"+i+".jsonl"));
const answer=verifyTransfers(witnesses,source,original.capacity_table_through_29,22,18);
assert.deepEqual(answer,summary.independent_physical_replay);
console.log(JSON.stringify(answer,null,2));
