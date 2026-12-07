import {readFileSync} from "node:fs";
import {solveAnchoredProfile} from "./replay-one-pair-at-51.mjs";

function peerAssignments67(sideA,sideB,exceptional,cb) {
  const pool = Array.from({length:33},(_,i)=>i+1).filter(k=>k!==17 && !exceptional.includes(k));
  const mid = Math.floor(pool.length/2), target = sideA**2/2;
  const lower=pool.slice(0,mid),upper=pool.slice(mid);
  function table(ks, visit){
    const size=2**ks.length,sums=new Int32Array(size),counts=new Uint8Array(size);
    for(let mask=0;mask<size;mask++){
      if(mask){const bit=mask&-mask,i=31-Math.clz32(bit);sums[mask]=sums[mask^bit]+ks[i]**2;counts[mask]=counts[mask^bit]+1}
      if(sums[mask]<=target && counts[mask]<=pool.length-11)visit(mask,sums[mask],counts[mask]);
    }
  }
  function balances(ks){let sum=0,bits=1n;for(const k of ks)if(k%2){bits|=bits<<BigInt(k);sum+=k}return sum%2===0 && !!((bits>>BigInt(sum/2))&1n)}
  const buckets=new Map();
  table(upper,(mask,sum,count)=>{if(!buckets.has(sum))buckets.set(sum,[]);buckets.get(sum).push([mask,count]);});
  let area=0, balanced=0;
  table(lower,(mask,sum,count)=>{
    for(const [hi,n]of buckets.get(target-sum)??[]){
      if(count+n<11||pool.length-count-n<11)continue;const A=[],B=[];
      for(let i=0;i<lower.length;i++)(mask&(1<<i)?A:B).push(lower[i]);
      for(let i=0;i<upper.length;i++)(hi&(1<<i)?A:B).push(upper[i]);
      if(A.some(k=>2*k>sideA)||B.some(k=>2*k>sideB))continue;
      area++;if(!balances(A)||!balances(B))continue;balanced++;if(cb)cb(A,B)
    }
  });
  return {area,balanced};
}

function checkPaired67(lib, pools, sides, budgets){
  const status=[new Map(),new Map()],sets=[pools.a,pools.b];
  const rows=pools.rows.map(row=>row.slice()),stats=[];
  for (const [axis,budget] of budgets) {
    const relevant=new Set(rows.flatMap(row=>row.map(pair=>pair[axis])));
    let attempted=0,excluded=0,found=0,nodes=0;
    for (const id of relevant) {
      if(status[axis].get(id)?.kind==="positive")continue;
      const ks=sets[axis][id],parts=ks.map(k=>[-k,k,2*k]).reverse();
      const r=lib.solveAnchoredProfile(parts,sides[axis],{budget,cache:Math.min(90000,budget)});
      attempted++;nodes+=r.nodes;
      if(r.solution){status[axis].set(id,{kind:"positive",tiles:r.solution});found++;}
      else if(!r.capped){excluded++;status[axis].set(id,{kind:"excluded"});}
    }
    for(let i=0;i<rows.length;i++)rows[i]=rows[i].filter(p=>status[axis].get(p[axis])?.kind!=="excluded");
    stats.push({axis,budget,attempted,excluded,found,nodes,remainingPairs:rows.reduce((a,r)=>a+r.length,0),remainingExceptional:rows.filter(r=>r.length).length});
    if(!rows.some(r=>r.length))break;
  }
  return {stats,rows,placements:status.map(m=>[...m.entries()].filter(([k,v])=>v.kind==="positive"))};
}

const input = JSON.parse(readFileSync(new URL("./side-111-first-pass.json",import.meta.url),"utf8"));
const decode = hex => {const mask=BigInt("0x"+hex);return Array.from({length:33},(_,i)=>i+1).filter(k=>((mask>>BigInt(k-1))&1n)!==0n)};
const inventories=[new Map(),new Map()], rows=[];
for (const hex of input.remainingExceptionalMasks) {
  const assignments=[];
  peerAssignments67(76,90,decode(hex),(a,b)=>{
    const pair=[a,b].map((ks,axis)=>{const key=ks.join(",");if(!inventories[axis].has(key))inventories[axis].set(key,inventories[axis].size);return inventories[axis].get(key)});
    assignments.push(pair);
  });
  rows.push(assignments);
}
const [a,b]=inventories.map(map=>[...map.keys()].map(row=>row.split(",").map(Number)));
if(a.length!==input.distinctCandidateSide76 || b.length!==input.distinctCandidateSide90 || rows.reduce((s,r)=>s+r.length,0)!==input.balancedOrdinaryAssignmentPairs) throw Error("Assignment inventory mismatch");
const result=checkPaired67({solveAnchoredProfile},{a,b,rows},[76,90],[[0,300],[1,300],[0,2400],[1,2400],[0,24000],[1,24000]]);
console.log(JSON.stringify({stats:result.stats,remaining:result.rows.flatMap((partners,i)=>partners.length?[{hex:input.remainingExceptionalMasks[i],partners:partners.map(([u,v])=>[a[u],b[v]])}]:[]),placements:result.placements},null,2));
