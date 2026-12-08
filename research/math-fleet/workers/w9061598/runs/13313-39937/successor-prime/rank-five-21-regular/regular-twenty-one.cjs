"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const {extended,seed} = require("../replay-rank-five-2p50.cjs");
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
 return {lowSeed:low,highSeedExclusive:high,goal:21,limitExclusive:2**50-1,
   stats:result.stats,boundary,fullRows:result.fullRows.length,
   fullRowsChunkHash:hash(digests.join("\n")+"\n"),
   boundaryHash:hash(result.survivors.map(z=>z.join(",")).join("\n")+"\n"),
   pool:[...pool].sort((a,b)=>a-b).map(String),maximum};
}

function perSeed(i) {
  const result = extended.boundedExtension(seed.kept.slice(i,i+1),21,2**50-1);
  return summarize(result,i,i+1,s=>crypto.createHash("sha256").update(s).digest("hex"));
}
if (require.main === module) {
  for (const file of fs.readdirSync(__dirname).filter(x=>/^seed-\d+-\d+\.json$/.test(x))) {
    const rows=JSON.parse(fs.readFileSync(path.join(__dirname,file),"utf8"));
    for (const row of rows) assert.deepEqual(row,perSeed(row.lowSeed));
    console.log("replayed",file);
  }
}
module.exports={perSeed};
