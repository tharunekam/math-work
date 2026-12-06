"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {neighborhoods} = require("./verify_weighted_21.cjs");
const {exactFactorialHeads} = require("./large_order_prefix.cjs");
const shared = require("./shared_prefix_windows.cjs");
const original = require("./linear_order_windows.cjs");
const record = require("./weighted-separation-14-shallow.json");

function verify() {
  const directory = __dirname;
  const lines = fs.readFileSync(path.join(directory,"weighted-separation-14-shallow.tsv"),"utf8").trimEnd().split("\n");
  const header = lines.shift();
  assert.equal(header, "ordinary\texceptional\tfirst_nodes\tfirst_peak\tfirst_last\tfirst_open\tsecond_group\tsecond_nodes\tsecond_peak\tsecond_last");
  const rows = lines.map(line=>line.split("\t").map(Number));
  const grid = neighborhoods(14);
  assert.equal(grid.weights.exceptions.length,record.neighborhoods);
  assert.equal(grid.neighbors.length,record.neighbors);
  assert.equal(grid.active.length,record.active_pairs);
  assert.equal(rows.length,record.orientations);
  assert.deepEqual(rows.map(r=>[r[0],r[1]+2]),grid.orientations);
  const byOrders = new Map(grid.active.map(r=>[r.p+"/"+r.q,r]));
  function checkGroup(engine, subset, opt, first, j) {
    const heads=exactFactorialHeads(subset.flatMap(row=>[row[0],row[1]+2]),opt.headBits);
    const unit=1n<<BigInt(opt.headBits-61);
    for(const row of subset) {
      const p=row[0],q=row[1]+2;
      const pair=byOrders.get(Math.min(p,q)+"/"+Math.max(p,q));
      assert(pair && pair.exponents.includes(14));
      for(const [order,k] of [[pair.p,pair.kp],[pair.q,pair.kq]]){
        const [lo,hi]=heads[order].map(BigInt);
        assert(BigInt(k)*unit<=lo && hi<=(BigInt(k)+2n)*unit);
      }
      const r=engine.replayLinearWindows(p,q,14,heads,opt.maxHeight,opt.guardBits,opt.extraBits);
      const result=[r.nodes,r.peak,r.stages.at(-1).last];
      assert.deepEqual(result,first?row.slice(2,5):row.slice(7,10));
      assert.equal(r.remaining,first?row[5]:0);
      if (!first) assert.equal(row[6],j);
    }
  }
  checkGroup(shared,rows,record.first,true,-1);
  const closed=rows.filter(r=>r[5]===0);
  assert.equal(closed.length,record.closed);
  assert.equal(rows.length-closed.length,record.open);
  assert.equal(rows.reduce((s,r)=>s+r[2],0),record.first.nodes);
  assert.equal(closed.reduce((s,r)=>s+r[2],0),record.first.closed_nodes);
  assert.equal(Math.max(...rows.map(r=>r[3])),record.first.peak);
  for(const r of rows) {
    if (r[5]) assert.deepEqual(r.slice(6),[-1,-1,-1,-1]);
    else assert(r[6]>=0 && r[6]<record.second.groups);
  }
  assert.deepEqual(closed.filter(r=>r[4]!==r[9]).map(r=>[r[0],r[1],r[4],r[9]]),record.last_disagreements);
  assert.equal(closed.reduce((s,r)=>s+r[7],0),record.second.nodes);
  if(process.argv.includes("--second-precision")) {
    for(let j=0;j<record.second.groups;j++) {
      checkGroup(original,closed.filter(r=>r[6]===j),record.second,false,j);
    }
  }
  console.log(record.closed+" minimum-14 cardinality pairs excluded; "+record.open+" need a deeper check.");
}
if (require.main===module) verify();
