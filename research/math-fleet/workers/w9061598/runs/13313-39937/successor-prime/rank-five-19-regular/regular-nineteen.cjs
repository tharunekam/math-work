"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const {extended,seed}=require("../replay-rank-five-2p50.cjs");
function summarize(result,low,high,hash){
 const pool=new Set(),boundary={}, v2=new Map(),core=[3,5,7,19,31,223,607];
 function weight(k){if(v2.has(k))return v2.get(k);let x=BigInt(k)+1n,n=0;while(x%2n===0n){x/=2n;n++;}v2.set(k,n);return n;}
 const coreValue=core.reduce((a,n)=>a*BigInt(n),1n),coreWeight=core.reduce((a,n)=>a+weight(n),0);
 let maximum={sum:-1},digests=[],chunk=[];
 for(const row of result.fullRows){
   let v=coreWeight,P=coreValue;
   for(const n of row){pool.add(n);v+=weight(n);P*=BigInt(n);}
   const bits=P.toString(2).length;
   if(v+bits>maximum.sum)maximum={sum:v+bits,valuation:v,productBits:bits,row:row.map(String)};
   chunk.push(row.join(","));
   if(chunk.length===512){digests.push(hash(chunk.join("\n")+"\n"));chunk=[];}
 }
 if(chunk.length)digests.push(hash(chunk.join("\n")+"\n"));
 for(const row of result.survivors)boundary[row.length]=(boundary[row.length]||0)+1;
 return {lowSeed:low,highSeedExclusive:high,goal:19,limitExclusive:2**50-1,
   stats:result.stats,boundary,fullRows:result.fullRows.length,
   fullRowsChunkHash:hash(digests.join("\n")+"\n"),
   boundaryHash:hash(result.survivors.map(z=>z.join(",")).join("\n")+"\n"),
   pool:[...pool].sort((a,b)=>a-b).map(String),maximum};
}
module.exports={summarize};
if(require.main===module){
 const [lo,hi]=process.argv.slice(2).map(Number);
 if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||lo>=hi||hi>seed.kept.length)throw Error("provide a valid nonempty half-open seed interval");
 const z=extended.boundedExtension(seed.kept.slice(lo,hi),19,2**50-1),hash=s=>crypto.createHash("sha256").update(s).digest("hex");
 console.log(JSON.stringify(summarize(z,lo,hi,hash)));
}
