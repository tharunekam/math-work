"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const {extended,seed}=require("./replay-rank-five-2p50.cjs");
const {makeWideTail,lowerForPrefix}=require("./wide-fixed-rank-tail.cjs");
const base=read("rank-five-2p50.json"),wide=read("wide-tail-2p52.json");
const expected=read("rank-five-sixteen-low.json");
const proof=extended.boundedExtension(seed.kept,17,2**50-1);
assert.deepEqual(JSON.parse(JSON.stringify(proof.stats)),expected.initialStats);
const counts={};
for(const row of proof.survivors)counts[row.length]=(counts[row.length]||0)+1;
assert.deepEqual(counts,expected.retainedLengths);
const pending14=proof.survivors.filter(x=>x.length===14);
assert.deepEqual(Array.from(pending14,x=>x.join(",")).sort(),base.fifteen.boundary.map(x=>x.join(",")).sort());
const extras=wide.rankFiveBoundary.flatMap((r,i)=>r.next.map(q=>({sourceIndex:i,q})));
assert.deepEqual(extras,expected.namedFourteenExtensions);
const rows=[...proof.survivors.filter(x=>x.length===15).map(x=>Array.from(x,String)),
  ...extras.map(x=>[...base.fifteen.boundary[x.sourceIndex].map(String),x.q])];
const model=makeWideTail({rank:5,minRRoot:2**52});
const records=rows.map((row,i)=>{
  const lower=lowerForPrefix(row,5),caps=[];
  let cut=54;
  for(;cut<=56;cut++){
    const upper=model.bound(row,(1n<<BigInt(cut))-1n).upper;
    caps.push(String(upper));if(upper<lower)break;
  }
  assert.ok(cut<=56);
  return {i,row,lower:String(lower),cut,caps};
});
assert.deepEqual(records,expected.rankFiveSixteenCuts);
const frequencies={};
for(const x of records)frequencies[x.cut]=(frequencies[x.cut]||0)+1;
assert.deepEqual(frequencies,expected.cutFrequencies);
console.log(proof.stats.full,"complete 17-node rows;",counts,"terminal rows;",frequencies,"16th-prime cutoffs");
