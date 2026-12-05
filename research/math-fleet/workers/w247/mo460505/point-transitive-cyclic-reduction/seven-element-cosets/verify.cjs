#!/usr/bin/env node
"use strict";
const assert=require("node:assert/strict");
const n=133, mod=x=>(x+n)%n;
const orders=[];
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)orders.push([i,j,3-i-j]);

// f(d) is the third point on {0,d}. One assigned triangle determines
// all six signed differences in its orbit under cyclic translation.
function addLine(f,T) {
  const input=[],output=[];
  for(const [i,j,k] of orders) {
    const d=mod(T[j]-T[i]), y=mod(T[k]-T[i]);
    if(d===0 || input.includes(d) || (f[d]>=0 && f[d]!==y))return false;
    input.push(d);
    output.push(y);
  }
  for(let i=0;i<6;i++) f[input[i]]=output[i];
  return true;
}

// A known product path which cannot have length 2, 3 or 5 already
// excludes a completion. Unknown values end the test of the current path.
function partialProductsPass(f) {
  const active=[];
  for(let d=0;d<n;d++)if(f[d]>=0)active.push(d);
  for(const x of active)for(const z of active) {
    let b=f[x]-z;
    if(b<0)b+=n;
    if(b===0 || b>66)continue;
    let y=(b+f[z])%n;
    if(y===x)return false;
    for(let k=2;k<=5;k++) {
      const a=f[y];
      if(a<0)break;
      let c=a-b;
      if(c<0)c+=n;
      if(f[c]<0)break;
      y=(b+f[c])%n;
      if(y===x) {
        if(k===4)return false;
        break;
      }
      if(k===5)return false;
    }
  }
  return true;
}

function checkSeed(initial,start) {
  const f0=new Int16Array(n).fill(-1);
  f0[0]=0;
  for(const T of initial)if(!addLine(f0,T))return {nodes:0,completable:false};
  let nodes=0;
  function search(S,f) {
    nodes++;
    const present=new Uint8Array(n);
    for(const x of S)present[x]=1;
    for(;;) {
      for(let i=0;i<S.length;i++)for(let j=0;j<i;j++) {
        const d=mod(S[j]-S[i]);
        if(f[d]<0)continue;
        const z=(S[i]+f[d])%n;
        if(!present[z]) {
          S.push(z);
          present[z]=1;
          if(S.length>13)return false;
        }
      }
      const tails=Array.from({length:67},()=>[]);
      for(let i=1;i<S.length;i++)for(let j=0;j<i;j++) {
        let d=mod(S[j]-S[i]), tail=S[i];
        if(d>66){d=n-d;tail=S[j]}
        tails[d].push(tail);
        if(tails[d].length>3)return false;
      }

      let changed=false;
      for(let d=1;d<=66;d++)if(tails[d].length===3) {
        const T=tails[d];
        const input=mod(T[1]-T[0]), output=mod(T[2]-T[0]);
        if(f[input]===output)continue;
        if(!addLine(f,T))return false;
        changed=true;
      }
      if(changed)continue;
      if(!partialProductsPass(f))return false;

      let candidates=null, chosen=-1;
      for(let d=1;d<=66;d++)if(tails[d].length) {
        const A=tails[d];
        if(S.length===13 && A.length===2)return false;
        if(f[d]>=0)continue;
        const t=A[0], ys=[];
        const possible=S.length===13 ? S : Array.from({length:n},(_,i)=>i);
        for(const z of possible) {
          const v=mod(z-t);
          // Distinct signed differences for {0,d,v}, disjoint from prior orbits.
          if(!v || v===d || v===n-d || 2*v%n===d || mod(v-d)===d)continue;
          if(f[v]>=0 || f[n-v]>=0 || f[mod(v-d)]>=0 || f[mod(d-v)]>=0)continue;
          let extra=0;
          for(const a of A)if(!present[(a+v)%n])extra++;
          if(S.length+extra<=13)ys.push(v);
        }
        if(!ys.length)return false;
        if(candidates===null || ys.length<candidates.length) {
          candidates=ys;
          chosen=d;
        }
      }
      if(candidates===null)return S.length===13;
      for(const v of candidates) {
        const next=f.slice();
        if(addLine(next,[0,chosen,v]) && search(S.slice(),next))return true;
      }
      return false;
    }
  }
  const completable=search(start.slice(),f0);
  return {nodes,completable};
}

function run() {
  const outside=Array.from({length:n},(_,i)=>i).filter(x=>x%19!==0);
  const first=outside.filter(x=>x%19===1);
  const fourSets=[[0,38,57,76],[0,19,38,76]];
  let assignments=0,searches=0,nodes=0,largestTree=0,survivors=0;
  for(const a of first)for(const b of outside)for(const c of outside) {
    assignments++;
    const initial=[[0,19,a],[0,38,b],[0,57,c]];
    for(const S of fourSets) {
      const r=checkSeed(initial,S);
      searches++;
      nodes+=r.nodes;
      largestTree=Math.max(largestTree,r.nodes);
      if(r.completable)survivors++;
    }
  }
  return {assignments,searches,nodes,largestTree,survivors};
}
const result=run();
assert.deepEqual(result,{assignments:111132,searches:222264,nodes:326293,largestTree:788,survivors:0});
console.log(JSON.stringify(result,null,2));
