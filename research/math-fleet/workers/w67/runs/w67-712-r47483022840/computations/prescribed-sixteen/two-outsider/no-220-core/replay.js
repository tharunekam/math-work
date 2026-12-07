"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process");
const {twoOutsiderFlags,independentFlags,colourTwoOut,oddCycle}=require("./engines"),receipt=require("./receipt.json");
const words=cp.execFileSync("git",["-C",process.argv[2],"cat-file","blob",receipt.inputs.E220],{maxBuffer:1024*1024}).toString().trim().split(/\s+/);
assert.equal(words.length,286);
const claims=fs.readFileSync(path.join(__dirname,"obstructions.tsv"),"utf8").trim().split("\n"),table=[],found=[],hist={};let nodes=0;
for(const [i,w]of words.entries()){
 const a=twoOutsiderFlags(w,220,333,o=>{
  const t=colourTwoOut(o);assert.equal(t.edges,undefined);nodes+=t.nodes;
  const cycle=oddCycle(o);assert.equal(cycle.length,3);
  found.push([i,o.u,o.v,o.A,o.B,cycle.join(",")].join("\t"));return null;
 });
 const b=independentFlags(w,220);
 for(const k of ["good","joins","singleFlags"])assert.equal(a.stats[k],b.stats[k]);
 assert.deepEqual(a.stats.histogram,b.stats.histogram);
 for(const [k,v]of Object.entries(a.stats.histogram))hist[k]=(hist[k]||0)+v;
 table.push([i,a.stats.singleFlags,a.stats.joins,a.stats.good]);
}
assert.deepEqual(table,require("./per-type.json"));assert.deepEqual(found,claims);assert.deepEqual(hist,receipt.degreeFeasible);assert.equal(nodes,receipt.binaryNodes);
console.log(JSON.stringify({types:words.length,flags:found.length,histogram:hist,threeCycleCertificates:found.length,nodes}));
