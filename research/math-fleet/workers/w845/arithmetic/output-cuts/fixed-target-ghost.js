"use strict";
const {signRows,product}=require("./frozen-raw-search");

function ghost(sequence,p) {
  const out=Array(sequence.length).fill(0);
  for(let n=1;n<sequence.length;++n){
    let z=n*sequence[n];
    for(let i=1;i<n;++i)z-=sequence[i]*out[n-i];
    out[n]=((z%p)+p)%p;
  }
  return out;
}
// Values of the j-th logarithmic coefficient over all signed length-j
// words. Small j permits an unconditional finite modular alphabet.
function smallGhosts(limit,p) {
  const vals=Array.from({length:limit+1},()=>new Set()),a=[1],u=[0];
  function step(n){
    let x=0;for(let j=1;j<n;++j)x-=a[j]*u[n-j];
    for(const v of [-1,1]){
      a[n]=v;u[n]=((x+n*v)%p+p)%p;vals[n].add(u[n]);
      if(n<limit)step(n+1);
    }
  }
  step(1);return vals;
}
function allowedDifferences(N,p,limit=17){
  const vals=smallGhosts(limit,p),ret=Array(N+1).fill(null);
  for(let n=1;n<=N;++n){
    const ks=[];for(let k=2;k<=9;++k)if(n%k===0)ks.push(k);
    if(ks.some(k=>n/k>limit))continue;
    let sums=new Set([0]);ks.sort((k,l)=>vals[n/k].size-vals[n/l].size);
    for(const k of ks){
      const next=new Set(),v=vals[n/k];
      if(sums.size*v.size>160000){sums=null;break;}
      for(const a of sums)for(const b of v)next.add((a+k*b)%p);
      sums=next;
    }
    ret[n]=sums;
  }
  return ret;
}

// The logarithmic derivative of every other raw factor vanishes at n if
// n is divisible by none of 2,3,5,7. Thus at those sites the first
// factor has the same logarithmic derivative as the observed product.
function listFirst(seed,N,options={}) {
  const {p=1000003,cap=10000000,held="",reverse=false,emit=null,differences=null}=options;
  if(p<2*N||N>200||held.length>N)throw Error("invalid horizon or modulus");
  const c=options.coefficients??product(signRows(seed,N),N); if(c.length<N+1||c[0]!==1)throw Error('invalid coefficient input'); const target=ghost(c.slice(0,N+1),p),a=[1],u=[0];
  const counts=Array(N+1).fill(0),supported=new Uint8Array(N+1);
  for(let n=1;n<=N;++n)supported[n]=[2,3,5,7].every(k=>n%k!==0)?1:0;
  let visits=0,complete=true;
  function dfs(n){
    if(++visits>cap){complete=false;return;}
    let v=0;
    for(let j=1;j<n;++j)v-=a[j]*u[n-j];
    const pref=held[n-1],choices=pref?[pref==="+"?1:-1]:(reverse?[-1,1]:[1,-1]);
    for(const sign of choices){
      const t=((v+n*sign)%p+p)%p;
      if(supported[n]&&t!==target[n])continue;
      if(differences&&differences[n]&&!differences[n].has((target[n]-t+p)%p))continue;
      a[n]=sign;u[n]=t;++counts[n];
      if(n===N){if(emit)emit(a.slice(1).map(v=>v===1?"+":"-").join(""));}
      else dfs(n+1);
      if(!complete)return;
    }
  }
  dfs(1);return {N,p,held,visits,complete,counts};
}
module.exports={ghost,listFirst,smallGhosts,allowedDifferences};
