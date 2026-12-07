"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),zlib=require("node:zlib");
const {twoOutsiderFlags,defectFlags,doubleCheckFlags,colourTwoOut,oddCycle}=require("./engines"),rec=require("./receipt.json");
const words=zlib.gunzipSync(cp.execFileSync("git",["-C",process.argv[2],"cat-file","blob",rec.source],{maxBuffer:20*1024*1024})).toString().trim().split(/\s+/);
const table=require("./per-type.json"),cert=fs.readFileSync(path.join(__dirname,"obstructions.tsv"),"utf8").trim().split("\n").sort();
const lines=[],h={};let tests=0,nodes=0,aug=0,positive=0,degree=0;
for(const [i,w]of words.entries()){
 let seen=0,localNodes=0;
 const a=twoOutsiderFlags(w,219,333,o=>{const d=colourTwoOut(o);assert(!d.edges);nodes+=d.nodes;localNodes+=d.nodes;return null;});
 assert.deepEqual([a.stats.singleFlags,a.stats.joins,a.stats.good,localNodes],table[i]);
 if(a.stats.good||process.argv.includes("--all-independent")){
  const b=doubleCheckFlags(w,219,333,o=>{const cy=oddCycle(o);assert.equal(cy.length,3);lines.push([i,o.u,o.v,o.A,o.B,cy.join(",")].join("\t"));seen++;return null;});
  assert.deepEqual(b.stats.histogram,a.stats.histogram);assert.equal(b.stats.good,seen);
  if(seen)positive++;
 }
 const d=defectFlags(w,219);aug+=d.stats.joins;degree+=d.stats.good;
 for(const [k,v]of Object.entries(a.stats.histogram))h[k]=(h[k]||0)+v;tests+=a.stats.good;
}
assert.equal(words.length,rec.ordinaryTypes);assert.deepEqual(lines.sort(),cert);assert.deepEqual(h,rec.blankCounts);assert.equal(tests,rec.feasibleFlags);assert.equal(positive,rec.positiveOrdinaryTypes);assert.equal(nodes,rec.decisionNodes);assert.equal(aug,0);assert.equal(degree,0);
console.log(JSON.stringify({types:words.length,tests,positive,threeCycleCertificates:cert.length,nodes,aug,degree,h}));
