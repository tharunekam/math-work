"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const vm = require("node:vm");
const originalPath = path.join(__dirname, "../global/rank-six-singleton-tail.js");
const source = fs.readFileSync(originalPath, "utf8");
// Keep every completed prefix from the original search, preserving its decisions.
const boundary = source.indexOf("function run()");
assert.ok(boundary > 0);
let shared = source.slice(0, boundary);
for (const [before, after] of [
  [
    "const stats={nodes:0,full:0,over:0,deficiency:0};",
    "const stats={nodes:0,full:0,over:0,deficiency:0}; const fullRows=[];"
  ],
  [
    "if(xs.length+1>=goal) stats.full++;",
    "if(xs.length+1>=goal) { stats.full++; fullRows.push([...xs,q]); }"
  ],
  [
    "return {stats,survivors,added:",
    "return {stats,fullRows,survivors,added:"
  ]
]) {
  assert.equal(shared.split(before).length, 2);
  shared = shared.replace(before, after);
}
const entry = "function run() {\n  const seed=initialMasks.map(mask=>initialPrimes.filter((q,i)=>(mask&2**i)!==0));\n  const base=makeModel({cutoff:2**45,pathThreshold:1e11,degree:2});\n  const medium=makeModel({cutoff:2**51,pathThreshold:1e14,degree:3});\n  const sharpened=makeModel({cutoff:2**52,pathThreshold:1e14,degree:3,singleton:true});\n  const a=base.prefixes(seed,33554433,2**33-1), b=base.prefixes(a.kept,2**33-1,2**40-1);\n  const c=medium.boundedExtension(b.kept,32,2**45-1);\n  const records=c.survivors.map(row=>sharpened.continuation(row,2**45-1,2**50-1));\n  const pool=[...new Set([3,5,7,19,31,223,607,...b.kept.flat(),...c.added,...records.flatMap(r=>r.known)])].sort((a,b)=>a-b);\n  return {ordinary:[...b.kept.filter(x=>x.length>=32).map(x=>x.slice(0,32)),...c.fullRows],edges:records,pool};\n}";

function scoreRankSix(result) {
  const core=[3,5,7,19,31,223,607], maxima=[0,0,0];
  const known=result.edges.flatMap(row=>row.known.map(q=>[...row.prefix,q]));
  let attaining=[];
  for (const row of [...result.ordinary,...known]) {
    if (row.length !== 32) throw Error("Unexpected length");
    const actual=[...core,...row];
    if (new Set(actual).size !== 39) throw Error("Repeated prime on a row");
    let sum=0,product=1n;
    for (const p of actual) {
      let x=BigInt(p)+1n;
      product*=BigInt(p);
      while ((x & 1n)===0n) {sum++;x>>=1n;}
    }
    const bits=product.toString(2).length;
    maxima[0]=Math.max(maxima[0],sum);
    maxima[1]=Math.max(maxima[1],bits);
    if (sum+bits>maxima[2]) {maxima[2]=sum+bits;attaining=row}
  }
  return {cases:result.ordinary.length,terminal_31:result.edges.length,
    known_continuations:known.length,maxima,attaining32:attaining,pool:result.pool};
}

const context = vm.createContext({});
const output = vm.runInContext(shared + entry + "\n(" + scoreRankSix.toString() + ")(run())", context);
const expected = JSON.parse(fs.readFileSync(path.join(__dirname,"rank-six-32-node-weights.json"),"utf8"));
assert.deepEqual(JSON.parse(JSON.stringify(output)), expected);
console.log(JSON.stringify({ordinary:output.cases, terminal:output.terminal_31,
  terminalContinuations:output.known_continuations, maxValuationPlusBits:output.maxima[2]}));
