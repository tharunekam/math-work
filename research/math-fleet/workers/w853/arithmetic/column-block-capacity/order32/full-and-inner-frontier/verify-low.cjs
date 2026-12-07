"use strict";
const fs = require("node:fs"), path = require("node:path"), zlib = require("node:zlib");
const assert = require("node:assert/strict");
const counter = require("./low-counter").lowCounter(32, 184);
const ledger = require("./joint-ledger.cjs");
const index = require("./second-low-counts.json"), original = require("./histogram.json");
const totalLow = counter.prefix([]);
assert.equal(String(totalLow), original.total);
assert.equal(String(totalLow), index.all);
let sum = 0n;
for (let d = 1; d < 32; d++) for (let e = 1; e < 32; e++) if (d !== e) {
  const key = [d,e], value = counter.prefix(key);
  assert.equal(String(value), index.pairs[key] || "0");
  sum += value;
}
assert.equal(sum, totalLow);
const unresolvedLeaves = new Map();
for (const file of require("./inner-index.json")) {
  const item = JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(path.join(__dirname,file),"utf8"),"base64")));
  unresolvedLeaves.set(item.prefix.join(","), item.p.open);
}
for (const q of require("./recipe-receipts.json").filter(q => q.verdict.open !== "0")) {
  const input = require("./stock-inputs.json"), load = require("./loader");
  const fast = fs.readFileSync(path.join(__dirname,"candidate-common-denominator.js"),"utf8");
  const r = require("./solve32.cjs").solve(load,input,fast,q.prefix,q.budget);
  assert.deepEqual(r.certified, q.verdict);
  const closed = new Set(r.ends.map(w => w.prefix.join(",")));
  unresolvedLeaves.set(q.prefix.join(","), r.p.open.filter(p => !closed.has(p.join(","))));
}
const factorial=[1n];
for(let j=1;j<=31;j++) factorial.push(BigInt(j)*factorial[j-1]);
let pendingLow=ledger.missing.reduce((v,p)=>v+counter.prefix(p),0n);
for(const z of ledger.partial){
  const leaves=unresolvedLeaves.get(z.prefix.join(","));
  assert(leaves);
  assert.equal(String(leaves.reduce((v,p)=>v+factorial[31-p.length],0n)),z.open);
  for(const p of leaves)pendingLow+=counter.prefix(p);
}
const result={n:32,cap:184,allLow:String(totalLow),unresolvedLow:String(pendingLow),
  coveredStrictLow:String(totalLow-pendingLow-BigInt(ledger.identity)),identity:ledger.identity,
  coveredStrictAll:String(factorial[31]-pendingLow-BigInt(ledger.identity))};
console.log(JSON.stringify(result));
module.exports=result;
