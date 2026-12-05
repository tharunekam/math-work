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
function deriv(f) {
  let p=0n;
  for (let i=1; i<=degree(f); i+=2) if (bit(f,i)) p |= X(i-1);
  return p;
}
function outerFromInner(g,v) {
  let outer=0n;
  const f=degree(v);
  while (g) {
    let r=degree(g);
    if (r%f) return null;
    const i=r/f;
    outer|=X(i);
    g^=power(v,i);
  }
  return outer;
}

function normalizedInner(g,j) {
  const m=degree(g), f=m/j;
  let v=X(f);
  for(let i=f-1;i>=0;--i) {
    if(bit(g^power(v,j),(j-1)*f+i))v^=X(i);
  }
  return v;
}
function check(maxD) {
  const folded=[0n,1n], count={pairs:0,candidate_odd_indices:0,odd_compositions:0,positive_wild_break_tests:0,derivatives_checked:0};
  const counterexamples=[];
  for(let i=2;i<=maxD;++i) folded.push(folded[i-1]^(folded[i-2]<<1n));
  for(let d=7;d<=maxD;d+=2){
    const m=(d-1)/2,ell=m&-m,r=m/ell;
    for(let u=3;u<=d-4;u+=2){
      const k=(d-u)/2,p=(u-1)/2,g=folded[u]<<BigInt(k);
      ++count.pairs;
      if(m%2===0){
        const evenPart=p%2===0?p:p+1;
        const top=evenPart&-evenPart;
        if(degree(deriv(g))!==m-top)throw Error("derivative degree at "+[d,u]);
        ++count.derivatives_checked;
      }
      for(let j=2;j<=m/k;++j){
        if(m%j)continue;
        const f=m/j;
        if(j%2===0) {
          if(j>r && degree(deriv(g))<=m-f-1)throw Error("forbidden even descent at "+[d,u,j]);
          ++count.positive_wild_break_tests;
          continue;
        }
        ++count.candidate_odd_indices;
        const v=normalizedInner(g,j), h=outerFromInner(g,v);
        if(h!==null){
          ++count.odd_compositions;
          counterexamples.push({d,u,k,j,f,inner:v.toString(16),outer:h.toString(16)});
        }
      }
    }
  }
  return {maxD,scope:"Every odd 3 <= u <= D-4, including exceptional D",count,counterexamples};
}
if(require.main===module)console.log(JSON.stringify(check(Number(process.argv[2]||511)),null,2));
