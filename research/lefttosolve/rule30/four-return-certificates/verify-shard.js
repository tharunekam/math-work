"use strict";
const clocked = require("./clocked-four-return.js");
const reference = require("./pure-power.js");

// Fix the lowest 'width' starting B bits, including the required black anchor.
// Earlier nodes occur in every shard extending them. Divide their totals by
// 2^(width-sites) when reconstructing the complete tree.
function run(rank,width,index,method) {
  if (!Number.isInteger(rank)||rank<0||rank>16) throw Error("Invalid dyadic rank");
  if (!Number.isInteger(width)||width<1||width>20) throw Error("Invalid shard width");
  if (!Number.isInteger(index)||index<0||index>=2**(width-1)) throw Error("Invalid shard index");
  if (method!=="clocked" && method!=="interleaved") throw Error("Choose clocked or interleaved");
  const prefix={width,word:1n+2n*BigInt(index)};
  if (method==="interleaved") {
    return {rank,width,index,method,counts:reference.interleavedTrace(2**rank,prefix)};
  }
  const result=clocked.search(rank,prefix);
  clocked.spatialVerify(result);
  return {rank,width,index,method,counts:result.exactWordCountsByWidth,
    wordHex:result.widestSurvivingWordHex};
}

function reconstruct(shards) {
  if (!shards.length) throw Error("Empty shard list");
  const {rank,width,method}=shards[0], size=2**(width-1);
  const keys=new Set(),totals=[];
  for (const row of shards) {
    if (row.rank!==rank||row.width!==width||row.method!==method||
        !Number.isInteger(row.index)||row.index<0||row.index>=size||keys.has(row.index)) {
      throw Error("Inconsistent or duplicate shard");
    }
    keys.add(row.index);
    row.counts.forEach((v,i)=>{totals[i]=(totals[i]||0)+v;});
  }
  if (keys.size!==size) throw Error("Incomplete shard list");
  return totals.map((sum,i)=>{
    const multiplicity=2**Math.max(0,width-i-1);
    if (sum%multiplicity!==0) throw Error("Inconsistent shallow count");
    return sum/multiplicity;
  });
}
module.exports={run,reconstruct};
if(require.main===module){
  const [rank,width,index]=process.argv.slice(2,5).map(Number);
  console.log(JSON.stringify(run(rank,width,index,process.argv[5])));
}
