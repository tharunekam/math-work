/** Phase-sensitive refinement for the last three possible stationary periods below 2520. */
import assert from "node:assert/strict";
import {boundRange,finalProfile} from "./stationary-range.mjs";

const scale=1048576;
const ceil=(a,b)=>Math.floor((a+b-1)/b);
function gcd(a,b) {while(b)[a,b]=[b,a%b];return a;}

function exclude(K,profile,r8,r9) {
  const rows=profile.orders.map((e,i)=>{
    const g=gcd(e,K);
    return {e,i,g,weight:ceil(scale*g,e)};
  });
  const tail=ceil(K*scale*profile.unclassified,profile.cutoff+1);
  const initial=[0,0,0,r8,r9];
  const holes=Array.from({length:K},(_,i)=>i).filter(k=>initial.every((v,i)=>k%rows[i].e!==v));
  let L=1;
  for(let i=0;i<initial.length;i++)if(initial[i]===0)L=L/gcd(L,rows[i].e)*rows[i].e;
  const symmetries=[];
  for(let a=0;a<K;a++)if(gcd(a,K)===1){
    for(let b=0;b<K;b+=L)if(initial.every((r,i)=>(a*r+b-r)%rows[i].e===0))symmetries.push([a,b]);
  }
  let nodes=0;
  function reject(H,pool,group) {
    nodes++;
    assert(H.length>0,"a complete stationary assignment survived");
    let upper=tail;
    const hist=new Map();
    for(const r of pool) {
      let h=hist.get(r.g);
      if(!h) {
        const count=new Uint32Array(r.g);
        let max=0;
        for(const k of H)max=Math.max(max,++count[k%r.g]);
        h={count,max};hist.set(r.g,h);
      }
      upper+=h.max*r.weight;
    }
    const slack=upper-H.length*scale;
    if(slack<0)return;
    let best=null;
    for(const r of pool) {
      if(r.e!==r.g)continue;
      const {count,max}=hist.get(r.g),minimum=max-Math.floor(slack/scale),options=[];
      for(let v=0;v<r.e;v++)if(count[v]>0&&count[v]>=minimum)options.push(v);
      if(!options.length)return;
      const score=options.length/(1+max/H.length);
      if(!best||score<best.score)best={r,options,score};
    }
    assert(best,"inconclusive phase upper bound");
    const {r,options}=best,nextPool=pool.filter(z=>z!==r),seen=new Set();
    options.sort((a,b)=>hist.get(r.g).count[b]-hist.get(r.g).count[a]);
    for(const v of options) {
      if(seen.has(v))continue;
      const stabilizer=[];
      for(const [a,b] of group) {
        const w=(a*v+b)%r.e;
        seen.add(w);
        if(w===v)stabilizer.push([a,b]);
      }
      reject(H.filter(k=>k%r.e!==v),nextPool,stabilizer);
    }
  }
  reject(holes,rows.slice(5),symmetries);
  return nodes;
}

const screen=boundRange(1680,2519);
assert.deepEqual(screen.remaining,[1680,2016,2160]);
const result=[];
for(const [d,K,third] of [[1680,5040,5],[2016,5040,7],[2160,4320,5]]) {
  const p=finalProfile(d);
  assert.deepEqual(p.orders.slice(0,5),[3,4,third,8,9]);
  const n=[];
  for(let r9=0;r9<3;r9++)for(let r8=0;r8<4;r8++)n.push(exclude(K,p,r8,r9));
  result.push({d,K,nodes:n});
}
assert.deepEqual(result.map(z=>z.nodes.reduce((s,v)=>s+v,0)),[10845,118,15261]);
console.log(JSON.stringify({first:1680,last:2519,result},null,2));
