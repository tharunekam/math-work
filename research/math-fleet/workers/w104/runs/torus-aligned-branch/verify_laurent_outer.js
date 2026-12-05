"use strict";

function degree(f) { return f === 0n ? -1 : f.toString(2).length - 1; }
function bit(f, i) { return (f >> BigInt(i)) & 1n; }
function X(i) { return 1n << BigInt(i); }
function multiply(a, b) {
  let p = 0n;
  while (b) {
    const t = b & -b;
    p ^= a << BigInt(degree(t));
    b ^= t;
  }
  return p;
}
function power(a, n) {
  let p = 1n;
  while (n) {
    if (n % 2) p = multiply(p,a);
    n = Math.floor(n/2);
    if (n) a = multiply(a,a);
  }
  return p;
}
function normalizedInner(g,j) {
  const m=degree(g), f=m/j;
  let v=X(f);
  for(let i=f-1;i>=0;--i) {
    if(bit(g^power(v,j),(j-1)*f+i))v^=X(i);
  }
  return v;
}

function reverseBits(p,n) {
  let q=0n;
  for(let i=0;i<=n;++i)if(bit(p,i))q|=X(n-i);
  return q;
}
function certify(dmax,kmax){
  const result={D_max:dmax,k_max:kmax,pairs:0,odd_candidates:0,matching_constants:0,compositions:[],local_exceptional:0};
  const p=[0n,1n];
  for(let i=2;i<=dmax+2*kmax;++i)p.push(p[i-1]^(p[i-2]<<1n));
  for(let d=7;d<=dmax;d+=2){
    const m=(d-1)/2, r=m/(m&-m);
    for(let k=2;k<=kmax;++k){
      const g=p[d+2*k], p0=g&-g;
      if(p0!==1n||!bit(g,1)||degree(g)!==m+k)throw Error("two-pole input");
      ++result.pairs;
      const b=k/(k&-k);
      if(k%2===1 ? r%k===0 : k-b===r)++result.local_exceptional;
      for(let j=3;j<=Math.min(k,r);j+=2){
        if(k%j || r%j)continue;
        ++result.odd_candidates;
        const a=k/j,h=m/j;
        const inf=normalizedInner(g>>BigInt(k),j);
        const zero=normalizedInner(reverseBits(g&(X(k+1)-1n),k),j);
        if(bit(inf,0)!==bit(zero,0))continue;
        ++result.matching_constants;
        const v=(inf<<BigInt(a))|reverseBits(zero&~1n,a);
        let rem=g,outer=0n;
        for(let i=j;i>=0;--i){
          if(bit(rem,k+i*h)){
            rem^=power(v,i)<<BigInt(k-i*a);
            outer|=X(i);
          }
        }
        if(!rem)result.compositions.push({d,k,j,v:v.toString(16),outer:outer.toString(16)});
      }
    }
  }
  return result;
}
if(require.main===module)console.log(JSON.stringify(certify(Number(process.argv[2]||255),Number(process.argv[3]||256)),null,2));
