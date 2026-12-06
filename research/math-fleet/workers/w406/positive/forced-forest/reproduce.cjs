#!/usr/bin/env node
// Replay the recorded W114 mixed tree. The observer only receives original decoder data.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const Module = require("node:module");
const root = process.argv[2] ?? ".";
const source = path.resolve(root,"research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical");
const working = path.resolve(root,"research/math-fleet/workers/w406");
const file = path.join(source,"47-degree-replay.cjs");
const readerSrc = fs.readFileSync(file,"utf8");
const blob = str => crypto.createHash("sha1").update("blob "+Buffer.byteLength(str)+"\0").update(str).digest("hex");
if(blob(readerSrc)!=="901a5273ac2c776c8e0540cbc5f5921e53c18df6") throw Error("Original degree reader changed");
const needle="    const children=eligible.filter(t=>t.q<z).map(t=>({", hook="    if(this.observe)this.observe(st,parent,{b,rows,eligible,tag,literal,mode,H,scale,floor,twice,z});";
if(readerSrc.split(needle).length!==2)throw Error("Ambiguous original step");
const observed = new Module(file,module);
observed.filename=file;
observed.paths=Module._nodeModulePaths(source);
observed._compile(readerSrc.replace(needle,hook+"\n"+needle),file);
const {DegreeReader} = observed.exports;
const math = require(path.join(source,"high_horizon.cjs"));
const {lowerForest}=require("./lower.cjs");
const {verifyForcedTree}=require("./verify.cjs");
const packet=fs.readFileSync(path.join(source,"47-degree-v2.lean"),"utf8");
if(blob(packet)!=="55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6")throw Error("Original packet changed");
const meta=JSON.parse(fs.readFileSync(path.join(source,"47-degree-v2-cursors.json"),"utf8"));
const large=process.argv.includes("--large"),cap=large?(1n<<90n)-1n:2147483647;
const certs=large?JSON.parse(fs.readFileSync(path.join(__dirname,"lucas-90.json"),"utf8")):[];
const archive=large?require("./verify-primes.cjs").verifyPrimeArchive(certs):null;
const chooser=large?require("./lucas.cjs").certifiedPrimes():null;
const reader=new DegreeReader(packet,meta), verify=verifyForcedTree(cap,archive?.prime), digest=crypto.createHash("sha256");
const outFile=process.argv.slice(3).find(s=>s!=="--large");
const out=outFile?fs.openSync(outFile,"w"):null;
try {
  const reference=lowerForest(reader,math,cap,rec=>{
    const t=rec.threshold;
    const row=t?[t.q,t.mersenne,t.charges.map(a=>a.q),rec.children.map(a=>String(a.b))]:null;
    const line=JSON.stringify(row)+"\n";
    digest.update(line);
    if(out!==null)fs.writeSync(out,line);
    verify.consume(row);
  },chooser?.prime);
  const independent=verify.finish();
  if(reference.reachable!==independent.states||reference.forced_edges!==independent.edges||
    reference.priced!==independent.priced||reference.terminal!==independent.terminal||
    reference.certificates!==independent.branching_certificates)throw Error("Projection disagrees with independent checker");
  console.log(JSON.stringify({reference,independent,preorder_sha256:digest.digest("hex")},null,2));
} finally {if(out!==null)fs.closeSync(out);}
