"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm"),assert=require("node:assert/strict");
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,"rank-five-2p50.json"),"utf8"));
const original=fs.readFileSync(path.join(__dirname,"../global/rank-six-singleton-tail.js"),"utf8");
let model=original.slice(original.indexOf("function makeModel"),original.indexOf("function run()"));
// Remove the 10321 mark and its multiplicative correction in the rank-five case.
// Retain completed rows and allow the starting cutoff to be supplied by the caller.
for(const [before,after] of [
  [
    "const marks = [10321,13313,39937];",
    "const marks = [13313,39937];"
  ],
  [
    "q>=8192",
    "q>=3967"
  ],
  [
    "10321**(options.degree+1)",
    "13313**(options.degree+1)"
  ],
  [
    "add(one,rational(1,10321n**4n)),",
    ""
  ],
  [
    "Math.max(2**40-1,xs.at(-1)+1)",
    "Math.max(options.start??3968,xs.at(-1)+1)"
  ],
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
]){
  assert.equal(model.split(before).length,2);
  model=model.replace(before,after);
}
const wrap=code=>vm.runInNewContext(code+"\nmakeModel");
const first=wrap(model)({cutoff:2**45,pathThreshold:1e11,degree:2,start:3968});
const seed=first.prefixes([[3967]],3968,2**24-1);
const plain=v=>JSON.parse(JSON.stringify(v));
assert.deepEqual(plain(seed.stats),receipt.baseline.statistics);
assert.equal(seed.kept.length,receipt.baseline.seeds);
const covered=new Set(receipt.poolCertificate.union);
assert.ok(seed.kept.flat().every(p=>covered.has(p)));
const extended=wrap(model.replace("10n**15n","10n**26n"))({cutoff:2**53,pathThreshold:1e14,degree:3,start:2**24-1,singleton:true});
for(const [length,key] of [[14,"fourteen"],[15,"fifteen"]]){
  const result=extended.boundedExtension(seed.kept,length,2**50-1);
  assert.ok(result.added.every(p=>covered.has(p)));
  assert.deepEqual(plain({stats:result.stats,boundary:result.survivors,additions:result.added,smallestGap:result.smallestGap}),receipt[key]);
}
if (require.main === module) console.log("All 169 initial states and both rank-five continuations reproduced.");
module.exports = { extended, seed };
