"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {censusSelectedSystems} = require("./rank21-census.cjs");
const {verifyTransfers} = require("./verify-physical.cjs");
const plans = require("./rank21-selected-systems.json");
const caps = [...require("../all-h3/result.json").capacity_table_through_29];
for(let n=30;n<=45;n++)caps.push(Math.min(...Array.from({length:29},(_,j)=>caps[j+1]+caps[n-j-1])));

function readLines(file) {
  return fs.readFileSync(file,"utf8").trim().split("\n").filter(Boolean).map(JSON.parse);
}
const archive = Array.from({length:6},(_,j)=>readLines(path.join(__dirname,"../all-h3","page-"+j+".jsonl"))).flat();
const mode = process.argv[2], part = Number(process.argv[3]);
assert(["physical","complete"].includes(mode) && Number.isInteger(part) && part>=0 && part<plans.prefix_groups.length,
  "usage: node replay-rank21-part.cjs physical|complete 0..7");
const dir = path.join(__dirname,"rank21","part-"+part);
const report = JSON.parse(fs.readFileSync(path.join(dir,"result.json"),"utf8"));
const rows = Array.from({length:report.witness_pages},(_,j)=>readLines(path.join(dir,"page-"+j+".jsonl"))).flat();
const replay = verifyTransfers(rows,archive,caps,21,19);
assert.deepEqual(replay,report.independent_physical_replay);
if(mode==="complete"){
  const sets = Object.fromEntries([17,18,19].map(k=>[k,readLines(path.join(__dirname,"../hereditary","minimal-cores-"+k+".jsonl"))]));
  const result=censusSelectedSystems(caps,archive,sets,plans.calibration.selected,plans.prefix_groups[part]);
  assert.deepEqual(result.witnesses,rows);
  assert.deepEqual(result.stats,report.census);
  assert.deepEqual(result.traversals,report.eight_bit_left_classes);
}
console.log(JSON.stringify({part,mode,replay},null,2));
