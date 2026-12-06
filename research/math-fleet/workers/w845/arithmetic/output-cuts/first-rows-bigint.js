"use strict";
const {signRows,product}=require("./frozen-raw-search");

// Exact-integer verifier with no modular sieve. Use a separate recurrence:
// divide x*C'(x) by C(x) once, then compare it with x*F'(x)/F(x)
// only at odd degrees not divisible by 3, 5 or 7.
function allFirstRows(seed,N) {
  const c=product(signRows(seed,N),N).map(BigInt),gc=[0n];
  for(let n=1;n<=N;++n){
    let v=BigInt(n)*c[n];for(let i=1;i<n;++i)v-=c[i]*gc[n-i];gc.push(v);
  }
  const bits=new Uint8Array(N+1),g=Array(N+1).fill(0n),counts=Array(N+1).fill(0);
  const wanted=Array.from({length:N+1},(_,n)=>!!(n%2&&n%3&&n%5&&n%7));
  let visits=0;const words=[];
  function rec(n){
    ++visits;
    let drift=0n;
    for(let i=1;i<n;++i)drift+=bits[i]?g[n-i]:-g[n-i];
    for(let bit=0;bit<=1;++bit){
      const v=drift+(bit?-BigInt(n):BigInt(n));
      if(wanted[n]&&v!==gc[n])continue;
      ++counts[n];bits[n]=bit;g[n]=v;
      if(n===N)words.push(Array.from(bits.slice(1),t=>t?"-":"+").join(""));
      else rec(n+1);
    }
  }
  rec(1);return {N,counts,visits,words};
}
module.exports={allFirstRows};
