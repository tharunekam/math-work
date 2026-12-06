"use strict";
const {signRows,product}=require("./frozen-raw-search");

// Count a prescribed affine stretch, grouping identical signed effects.
// After the exact prefix of degree B each term below 2(B+1) contains at
// most one unknown. The cache key contains every remaining coefficient.
function countAffine(words,B,target,cap=10000000) {
  const H=target.length-1;
  if(H>=2*(B+1)||B>=H||H>200)throw Error("not an affine stretch");
  const a=signRows(words,B),base=product(a,H),r=base.map((v,i)=>v-target[i]);
  if(r.slice(0,B+1).some(Boolean))throw Error("wrong fixed output");
  const q=a.map((_,k)=>product(a,H-B-1,k));
  const choices=Array(H+1),mass=Array.from({length:H+2},()=>new Int32Array(H+1));
  const memo=Array.from({length:H+1},()=>new Map());
  for(let d=H;d>B;--d){
    const ks=Array.from({length:9},(_,i)=>i).filter(i=>d%(i+1)===0);
    for(let n=d;n<=H;++n){
      let m=mass[d+1][n];
      for(const k of ks)m+=Math.abs(q[k][n-d]);
      mass[d][n]=m;
    }
    const grouped=new Map();
    for(let mask=0;mask<2**ks.length;++mask){
      const v=new Int32Array(H-d+1);
      for(let i=0;i<ks.length;++i)for(let n=d;n<=H;++n)
        v[n-d]+=((mask>>i)&1?-1:1)*q[ks[i]][n-d];
      const key=v.join(",");
      if(grouped.has(key))++grouped.get(key).multiplicity;
      else grouped.set(key,{v,multiplicity:1});
    }
    const split=new Map();
    for(const e of grouped.values()){
      if(!split.has(e.v[0]))split.set(e.v[0],[]);
      split.get(e.v[0]).push(e);
    }
    choices[d]=split;
  }
  let visits=0,hits=0,aborted=false;
  function dfs(d){
    const key=d>H-11?r.slice(d).join(","):null;
    if(key!==null&&memo[d].has(key)){++hits;return memo[d].get(key);}
    if(++visits>cap){aborted=true;return 0;}
    let total=0;
    for(const {v,multiplicity} of choices[d].get(-r[d])||[]){
      if(d===H){total+=multiplicity;continue;}
      let possible=true;
      for(let n=d+1;n<=H;++n)if(Math.abs(r[n]+v[n-d])>mass[d+1][n]){
        possible=false;break;
      }
      if(!possible)continue;
      for(let n=d+1;n<=H;++n)r[n]+=v[n-d];
      total+=multiplicity*dfs(d+1);
      for(let n=d+1;n<=H;++n)r[n]-=v[n-d];
      if(aborted)break;
    }
    if(!Number.isSafeInteger(total))throw Error("unsafe total");
    if(key!==null&&!aborted)memo[d].set(key,total);
    return total;
  }
  const count=dfs(B+1);return {count,visits,hits,complete:!aborted};
}
module.exports={countAffine};
