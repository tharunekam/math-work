"use strict";
const {readFileSync} = require("node:fs");
const {createHash} = require("node:crypto");
const {closures} = require("./watched_units.cjs");

function sha(raw) { return createHash("sha256").update(raw).digest("hex"); }
function cnf(raw) { return raw.trim().split("\n").slice(1).map(line => line.trim().split(/\s+/).map(Number).slice(0,-1)); }
const [input, geometricFile, receiptFile] = process.argv.slice(2);
const raw = readFileSync(input,"ascii"), geometric = readFileSync(geometricFile,"ascii");
const receipt = JSON.parse(readFileSync(receiptFile,"utf8"));
if (sha(raw) !== "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729" ||
    sha(geometric) !== "771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e") throw Error("Input identity");
const original = cnf(raw), row = cnf(geometric)[29], decisions = receipt.positives;
if (decisions.length !== 18 || row.join(",") !== receipt.source_geometry_row.join(",")) throw Error("Incorrect subtree input");
const total = 2**decisions.length, conflicts = new Uint8Array(total);
function guard(mask) { return decisions.filter((_,k) => mask & (1<<k)); }
for (let start=0; start<total; start+=2048) {
  const batch=Array.from({length:Math.min(2048,total-start)},(_,k)=>guard(start+k));
  const checks=closures(original,[row],batch);
  checks.forEach((value,i)=>{conflicts[start+i]=value===null?1:0;});
}
const minima=[];
for (let mask=0; mask<total; mask++) {
  if (!conflicts[mask]) continue;
  if (decisions.every((_,k)=>!(mask & (1<<k)) || !conflicts[mask ^ (1<<k)])) minima.push(guard(mask));
}
if (JSON.stringify(minima)!==JSON.stringify(receipt.minima)) throw Error("Minimal subsets changed");
const count=conflicts.reduce((s,n)=>s+n,0);
if (count!==receipt.conflicts || total!==receipt.subsets || closures(original,[],minima).some(x=>x===null)) throw Error("Refutation census");
console.log(JSON.stringify({subsets:total, direct_conflicts:count, minimal_all_red_guards:minima}));
