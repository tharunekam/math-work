"use strict";

const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {neighborhoods} = require("./verify_weighted_21.cjs");
const {exactFactorialHeads} = require("./large_order_prefix.cjs");
const shared = require("./shared_prefix_windows.cjs");
const original = require("./linear_order_windows.cjs");
const certificate = require("./weighted-separation-15.json");

function verify() {
  const grid = neighborhoods(15);
  assert.equal(grid.neighbors.length, certificate.neighbor_pairs);
  assert.equal(grid.weights.exceptions.length, certificate.neighborhoods);
  assert.equal(grid.active.length, certificate.active_pairs);
  assert.equal(grid.orientations.length, certificate.orientations);

  const input = fs.readFileSync(path.join(__dirname, "weighted-separation-15.tsv"), "utf8").trimEnd();
  const [header, ...lines] = input.split("\n");
  assert.equal(header, "ordinary\texceptional\tshallow_last\tshallow_live\tfirst_nodes\tfirst_peak\tfirst_last\tsecond_nodes\tsecond_peak\tsecond_last");
  const rows = lines.map(line => line.split("\t").map(Number));
  assert.deepEqual(rows.map(r => [r[0],r[1]+2]),grid.orientations);
  const key = (p,q) => Math.min(p,q)+"/"+Math.max(p,q);
  const pairs = new Map(grid.active.map(q=>[key(q.p,q.q),q]));
  const summarize = (row,run,i) => assert.deepEqual(
    [run.nodes,run.peak,run.stages.at(-1).last],row.slice(i,i+3));
  function headsFor(selected, bits) {
    const heads = exactFactorialHeads(selected.flatMap(row=>[row[0],row[1]+2]),bits);
    const unit=1n<<BigInt(bits-61);
    for(const row of selected){
      const pair=pairs.get(key(row[0],row[1]+2));
      for(const [order,k] of [[pair.p,pair.kp],[pair.q,pair.kq]]){
        const [lo,hi]=heads[order].map(BigInt);
        assert(BigInt(k)*unit<=lo && hi<=(BigInt(k)+2n)*unit);
      }
    }
    return heads;
  }
  function run(engine,row,heads,opt) {
    return engine.replayLinearWindows(row[0],row[1]+2,15,heads,opt.maxHeight,opt.guardBits,opt.extraBits);
  }
  const first=certificate.shallow_first;
  const firstHeads=headsFor(rows,first.headBits);
  let total=0,peak=0;
  for(const row of rows){
    const result=run(shared,row,firstHeads,first);
    assert.deepEqual([result.stages.at(-1).last,result.remaining],row.slice(2,4));
    total+=result.nodes;peak=Math.max(peak,result.peak);
    if(!row[3])summarize(row,result,4);
  }
  assert.equal(total,certificate.initial_search_nodes);
  assert.equal(peak,certificate.initial_peak);
  const deep=rows.filter(row=>row[3]>0);
  assert.equal(deep.length,certificate.initial_open);
  const second=process.argv.includes("--second-precision");
  if(second) {
    const opts=certificate.shallow_second;
    const shallowHeads=headsFor(rows,opts.headBits);
    for(const row of rows.filter(r=>!r[3])) {
      const result=run(original,row,shallowHeads,opts);
      summarize(row,result,7);
      assert.equal(result.remaining,0);
    }
  }
  for(const group of certificate.deep_groups) {
    const subset=deep.filter(row=>group.orders.some(([c,n])=>c===row[0]&&n===row[1]));
    const options=second?[group.first,group.second]:[group.first];
    for(const opt of options) {
      const heads=headsFor(subset,opt.headBits);
      for(const row of subset){
        const result=run(shared,row,heads,opt);
        assert.equal(result.remaining,0);
        summarize(row,result,opt===group.first?4:7);
      }
    }
  }
  assert.deepEqual(certificate.deep_groups.flatMap(g=>g.orders.map(v=>v.join("/"))).sort(),deep.map(r=>r.slice(0,2).join("/")).sort());
  for(const row of rows) assert.equal(row[6],row[9]);
  assert.equal(Math.max(...rows.map(r=>r[6])),certificate.last_occupied_exponent);
  assert.equal(Math.max(...rows.map(r=>Math.max(r[5],r[8]))),certificate.peak_width);
  assert.equal(rows.reduce((sum,r)=>sum+r[4],0),certificate.first_completed_search_nodes);
  assert.equal(rows.reduce((sum,r)=>sum+r[7],0),certificate.second_completed_search_nodes);
  console.log("All "+rows.length+" minimum-15 cardinality orientations have empty frontiers.");
}
if (require.main === module) verify();
