"use strict";
const {search}=require("./prefix-search");
const {verifyShard}=require("./verify-prefix-shard");
const {makePermanent}=require("./half-permanent");
const {makeColexLower}=require("./colex-lower");
const {exact:twoEndedPermanent}=require("./two-ended-permanent");
const natural=require("../natural-normalized-21-169.json");
function generate(n,first,fixedPrefix=[first],energyTable=null){
  const q=search(n,first,12000,n-3,fixedPrefix,energyTable);
  const reference=natural.rows.find(r=>r.order===n);
  const exact=[];let oracle=null,compactOracle=null;
  for(const prefix of q.open){
    const rest=[];for(let d=1;d<n;d++)if(!prefix.includes(d))rest.push(d);
    if(rest.length!==2)throw Error("search budget left a prefix of depth "+prefix.length);
    for(const tail of [rest,rest.slice().reverse()]){
      const completed=prefix.concat(tail),f=Array(n).fill(0);
      completed.forEach((d,i)=>{f[d]=i+1;});
      // The hybrid replay checks every compact leaf using the same directed integer bound.
      if(energyTable&&n===26){
        if(!compactOracle)compactOracle=makeColexLower(n,32);
        const lower=compactOracle(f);
        if(lower>BigInt(reference.permanent)){
          exact.push({prefix:completed,compactLower:String(lower)});
          continue;
        }
      }
      if(!oracle){
        if(n>29)oracle=f=>BigInt(twoEndedPermanent(n,f).permanent);
        else oracle=n>=24?makeColexLower(n):makePermanent(n);
        const ref=BigInt(reference.permanent),baseline=oracle(Array.from({length:n},(_,i)=>i));
        if(baseline>ref||baseline*1000000n<ref*999999n||((n<24||n>29)&&baseline!==ref))throw Error("natural calibration");
      }
      const v=oracle(f);
      if(v<=BigInt(reference.permanent))throw Error("comparison requires review at "+JSON.stringify(f));
      exact.push(n>=24&&n<=29?{prefix:completed,certifiedLower:String(v)}:{prefix:completed,exact:String(v)});
    }
  }
  q.cuts.push(...exact);q.open=[];
  return {packet:q,exact:exact.length};
}
function build(n,first,fixedPrefix=[first],energyTable=null){
  const result=generate(n,first,fixedPrefix,energyTable);
  return {...result,receipt:verifyShard(result.packet)};
}
module.exports={build,generate};
if(require.main===module){
  const fs=require("node:fs"),zlib=require("node:zlib"),crypto=require("node:crypto");
  const result=build(Number(process.argv[2]),Number(process.argv[3]));
  const bytes=Buffer.from(JSON.stringify(result.packet)+"\n");
  fs.writeFileSync(process.argv[4],zlib.gzipSync(bytes));
  console.log(JSON.stringify({...result.receipt,exactFallbacks:result.exact,uncompressedSHA256:crypto.createHash("sha256").update(bytes).digest("hex")}));
}
