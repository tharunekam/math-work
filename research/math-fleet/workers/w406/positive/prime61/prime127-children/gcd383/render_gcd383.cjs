#!/usr/bin/env node
"use strict";
// Fold checked proper divisors into the original 251 gcd buckets. The pinned
// numerical data are proposals; the Lean proof uses Nat.gcd_dvd_left.
const fs = require("node:fs");
const crypto = require("node:crypto");
const path = require("node:path");
if (process.argv.length !== 4) throw Error("Usage: node render_gcd383.cjs <repository> <output.lean>");
const repo = path.resolve(process.argv[2]);
const read = (name,digest) => {
  const bytes=fs.readFileSync(path.join(repo,name));
  const actual=crypto.createHash("sha256").update(bytes).digest("hex");
  if(actual!==digest) throw Error("Input SHA256 mismatch "+name);
  return bytes.toString("utf8");
};
const source=read("research/math-fleet/workers/w406/positive/prime61/prime127-children/cached383/Prime383Cached.lean","fd1955cb4df42212a9710ac68a97f2c9fc514b898bbe40e36728419dacb2d684");
const tsv=read("research/math-fleet/workers/w406/positive/prime61/prime127-children/cached383/proper-divisors.tsv","69c5bb9ea5a50018ed8a35312af906f616eb20b48bbb8d26d9bb3349a89e06ca");
const begin=source.indexOf("private def w47FactorBins");
const end=source.indexOf("private def w47BloomA",begin);
const bins=source.slice(begin,end).match(/0x[0-9a-f]+/g).map(BigInt);
if(bins.length!==251)throw Error("Expected 251 original buckets");
const rows=tsv.trimEnd().split("\n").slice(1).map(line=>line.split("\t"));
if(rows.length!==4860)throw Error("Expected 4860 exact proper-divisor witnesses");
for(const [input,factor] of rows) {
  const q=BigInt(input),d=BigInt(factor);
  if(!(1n<d&&d<q&&q%d===0n))throw Error("Invalid proper divisor for "+q);
  const i=Number(q%251n);
  if(bins[i]%d!==0n)bins[i]*=d;
}
let replacement="private def w47FactorBins : Array ℕ := #[\n";
for(let i=0;i<bins.length;i+=8)replacement+="    "+bins.slice(i,i+8).map(n=>"0x"+n.toString(16)).join(",")+(i+8<bins.length?",\n":"]\n\n");
let result=source.slice(0,begin)+replacement+source.slice(end);
const h=result.indexOf("private def hintWords"),e=result.indexOf("private def eFor",h);
if(h<0||e<h)throw Error("Expected original guarded lookup block");
result=result.slice(0,h)+"private def isComp (q : ℕ) : Bool := or (smallComp q) (w47Residual q)\n\n"+result.slice(e);
const old="  · rcases guardedResidual_sound hs with original | ⟨d,large,small,divides⟩\n    · exact not_prime_of_w47Residual original\n    · exact compositeDivisor (d:=d) large small divides";
if(result.split(old).length!==2)throw Error("Ambiguous residual soundness use");
result=result.replace(old,"  · exact not_prime_of_w47Residual hs");
const raw=Buffer.from(result);
if(raw.length!==519553||crypto.createHash("sha256").update(raw).digest("hex")!=="7d2dfd86a6ca310c5ba045cfe860bc8236143ab891406a0191f1722af9e60980")throw Error("Generated candidate mismatch");
fs.writeFileSync(path.resolve(process.argv[3]),raw);
