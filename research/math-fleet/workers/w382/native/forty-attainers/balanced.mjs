/** Enumerate the indicated ordinal residue in one physical suffix-rank of the 20+20 case. */
import {createHash} from "node:crypto";
import {cap23,generateRank} from "./physical.mjs";
import {enumerateRight} from "./right.mjs";

function balancedRank(rank,shard,shards,cap) {
 const result={rank,shard,shards,words:0,all_rank_words:0,nodes:0,leaves:0,nearBranches:0,rightBranches:0,
 rootClosed:0,maxNodes:0,maxDepth:0,fibres:0,maxFibre:0,masks:[]},words=[];
 function flush(){
  if(!words.length)return;
  const r=enumerateRight(words,cap,20);
  for(const k of ["words","nodes","leaves","nearBranches","rightBranches","rootClosed","fibres"])result[k]+=r[k];
  for(const k of ["maxDepth","maxNodes","maxFibre"])result[k]=Math.max(result[k],r[k]);
  result.masks.push(...r.masks);
  words.length=0;
 }
 const start=Date.now();
 const left=generateRank(rank,{push(w){
   const ordinal=result.all_rank_words++;
   if(ordinal%shards===shard){words.push(w);if(words.length===8192)flush();}
 }},20);flush();
 if(left.physical_words!==result.all_rank_words||result.words!==Math.floor((result.all_rank_words+shards-1-shard)/shards))
   throw Error("Incomplete rank allocation");
 result.masks.sort((a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0);
 if(new Set(result.masks).size!==result.masks.length)throw Error("Repeated balanced board");
 result.attainers=result.masks.length;
 result.sorted_decimal_lines_sha256=createHash("sha256").update(result.masks.map(x=>x+"\n").join("")).digest("hex");
 result.ms=Date.now()-start;
 return result;
}

const [rank,shard=0,shards=1]=process.argv.slice(2).map(Number);
if (!Number.isInteger(rank)||rank<7||rank>14||!Number.isInteger(shards)||shards<1||!Number.isInteger(shard)||shard<0||shard>=shards)
  throw Error("Usage: node balanced.mjs RANK [SHARD SHARDS]");
console.log(JSON.stringify(balancedRank(rank,shard,shards,cap23()),null,2));
