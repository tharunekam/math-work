"use strict";
// Coefficient test for assigning the cumulative weights x1+...+xj to path distance bands.
// Every nonnegative intermediate coefficient is at most (n!)^2, below 2^53 for n<=10.
function schedule(n){
  const m=n-1,rad=n+1,places=Array.from({length:m},(_,i)=>rad**i);
  const exps=[],where=new Map();
  function enumerate(left,p,q) {
    if(p===m-1) {
      q.push(left);where.set(q.reduce((s,a,i)=>s+a*places[i],0),exps.length);
      exps.push(q);return;
    }
    for(let v=0;v<=left;v++)enumerate(left-v,p+1,[...q,v]);
  }
  enumerate(n,0,[]);
  const bin=Array.from({length:n+1},(_,i)=>{
    const r=[1];for(let j=1;j<=i;j++)r.push(r.at(-1)*(i-j+1)/j);return r
  });
  const kernels=[];
  for(let l=m-1;l>0;l--) {
    const K=[];
    for(let i=0;i<exps.length;i++){
      const e=exps[i],count=e[l],v=e.reduce((s,a,j)=>s+a*places[j],0);
      for(let j=1;j<=count;j++)K.push(i,where.get(v+j*(places[l-1]-places[l])),bin[count][j]);
    }
    kernels.push(Int32Array.from(K));
  }
  const counts=new Map(),mask=(1<<n)-1;
  function step(i,used,key) {
    if(i===n) {counts.set(key,(counts.get(key)||0)+1);return;}
    let rem=mask & ~used & ~(1<<i);
    for(;rem;rem&=rem-1) {
      const bit=rem&-rem,j=31-Math.clz32(bit);
      step(i+1,used|bit,key+places[Math.abs(i-j)-1]);
    }
  }
  step(0,0,0);
  const mons=[...counts].map(([key,v])=>[exps[where.get(key)],v]);
  function calc(f) {
    let curr=new Float64Array(exps.length),tmp=new Float64Array(exps.length);
    for(const [e,v]of mons){
      let ix=0;for(let j=0;j<m;j++)ix+=e[j]*places[f[j]-1];curr[where.get(ix)]+=v;
    }
    for(const K of kernels) {
      tmp.set(curr);for(let h=0;h<K.length;h+=3)tmp[K[h+1]]+=curr[K[h]]*K[h+2];[curr,tmp]=[tmp,curr];
    }
    return curr;
  }
  return {calc,exps,mons:mons.length};
}
function permute(n,callback) {
  const b=new Array(n).fill(0);
  function rec(i,m) {
    if(i===n)return callback(b);
    for(let q=m;q;q&=q-1) {
      const bit=q&-q;b[i]=32-Math.clz32(bit);const y=rec(i+1,m^bit);if(y)return y;
    }
  }
  return rec(0,(1<<n)-1);
}
function verify(n,transpositionsOnly=false) {
  if(!Number.isInteger(n)||n<3||n>10)throw Error("exact integer range 3..10");
  const data=schedule(n),id=Array.from({length:n-1},(_,i)=>i+1);
  const base=data.calc(id);
  let tested=0;
  function test(f) {
    const p=data.calc(f);tested++;
    for(let i=0;i<p.length;i++) {
      if(!Number.isSafeInteger(p[i]))throw Error("noninteger coefficient");
      if(p[i]<base[i])throw Error(JSON.stringify({n,f,term:data.exps[i],natural:base[i],actual:p[i]}));
    }
  }
  if(transpositionsOnly) {
    for(let i=0;i<n-1;i++)for(let j=i+1;j<n-1;j++) {
      const f=id.slice();[f[i],f[j]]=[f[j],f[i]];test(f);
    }
  } else permute(n-1,test);
  return {n,mode:transpositionsOnly?"all transpositions":"all permutations",tested,naturalMonomials:base.filter(x=>x>0).length};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify([...Array.from({length:7},(_,i)=>verify(i+3)),verify(10,true)],null,2));
