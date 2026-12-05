#!/usr/bin/env node
"use strict";
const assert=require("node:assert/strict");
const n=133, mod=x=>(x%n+n)%n;

function verify(u) {
  const used=new Uint8Array(n), choices=[];
  for (let x=1; x<n; x++) {
    if (used[x]) continue;
    const T=[x,x*u%n,(x*u%n)*u%n];
    for (const v of T) used[v]=used[n-v]=1;
    choices.push([1,-1].map(sign=>{
      const L=T.map(v=>mod(sign*v)), entries=[];
      for (let i=0;i<3;i++) for(let j=0;j<3;j++) if(i!==j)
        entries.push([mod(L[j]-L[i]),mod(L[3-i-j]-L[i])]);
      return entries;
    }));
  }
  assert.equal(choices.length,22);

  const f=new Uint8Array(n), atOne=new Uint8Array(n);
  function setChoice(i,sign) {
    for (const [d,v] of choices[i][sign]) {
      f[d]=v;
      atOne[(d+1)%n]=(v+1)%n;
    }
  }
  for (let i=0;i<22;i++) setChoice(i,0);
  atOne[1]=1;
  const representatives=choices.map(pair=>pair[0][0][0]);
  const primaryRejections=new Uint32Array(n), otherRejections=new Uint32Array(n);
  let passOne=0,passAll=0;
  for(let k=0;k<2**22;k++) {
    const mask=k^(k>>>1);
    if(k) {
      const bit=31-Math.clz32(k&-k);
      setChoice(bit,(mask>>>bit)&1);
    }
    let good=true;
    for(let x=2;x<n;x++) {
      let y=x;
      for(let j=0;j<30;j++) y=atOne[f[y]];
      if(y!==x) {primaryRejections[x]++;good=false;break}
    }
    if(!good) continue;
    passOne++;
    for(const b of representatives) {
      for(let x=0;good&&x<n;x++) {
        let y=x;
        for(let j=0;j<30;j++) {
          const a=f[y];
          y=f[a>=b?a-b:a+n-b]+b;
          if(y>=n)y-=n;
        }
        if(y!==x){otherRejections[b]++;good=false}
      }
      if(!good)break;
    }
    if(good)passAll++;
  }
  const counts=a=>Array.from(a).flatMap((count,i)=>count?[[i,count]]:[]);
  return {u,classes:choices.length,tables:2**22,passOne,passAll,
          primaryRejections:counts(primaryRejections),otherRejections:counts(otherRejections)};
}
const result=[verify(11),verify(30)];
assert.deepEqual(result.map(r=>[r.passOne,r.passAll]),[[300518,0],[301536,0]]);
console.log(JSON.stringify(result,null,2));
