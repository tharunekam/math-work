"use strict";
// Pack exponents of x,y,z,delta in a power-of-32 radix.
const X=1,Y=32,Z=1024,DELTA=32768;
function increment(poly,key,amount) {
  poly.set(key,(poly.get(key)||0n)+amount);
}
function localMatrix(n,triangles) {
  const a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>2*Math.abs(i-j)));
  for(const i of triangles) {
    for(const [u,v,k] of [[i,i+1,1],[i+1,i+2,1],[i,i+2,-2]]) {
      a[u][v]+=k; a[v][u]+=k;
    }
  }
  return a;
}
function effectivePermanent(n,triangles,rightExteriorOnly) {
  const a=localMatrix(n,triangles);
  const basis=Array.from({length:n},(_,i)=>rightExteriorOnly?[1,n-1-i]:[n-1-i,i]);
  const dp=[new Map([[0,1n]])],sizes=new Uint8Array(2**n);
  for(let mask=1;mask<2**n;++mask) {
    const i=(sizes[mask]=1+sizes[mask&(mask-1)])-1;
    const row=new Map();
    for(let bits=mask;bits;bits&=bits-1) {
      const bit=bits&-bits,j=31-Math.clz32(bit);
      const [a0,a1]=basis[i],[b0,b1]=basis[j];
      const entry=[[0,a[i][j]],[X,a0*b0],[Y,a0*b1+a1*b0],[Z,a1*b1]];
      for(const [exp,coeff] of dp[mask^bit]) {
        for(const [shift,w] of entry) if(w) increment(row,exp+shift,BigInt(w)*coeff);
      }
    }
    dp[mask]=row;
  }
  return dp.at(-1);
}
function normalizeDifference(before,after) {
  const result=new Map();
  for(const key of new Set([...before.keys(),...after.keys()])) {
    const coeff=(after.get(key)||0n)-(before.get(key)||0n);
    if(!coeff) continue;
    const a=key%32,b=(key>>5)%32,c=(key>>10)%32,degree=Math.min(a,c);
    let binomial=1n;
    for(let k=0;k<=degree;++k) {
      // x^a y^b z^c = x^(a-degree)y^b z^(c-degree)(y^2+delta)^degree.
      const newKey=(a-degree)*X+(b+2*(degree-k))*Y+(c-degree)*Z+k*DELTA;
      increment(result,newKey,binomial*coeff);
      binomial=binomial*BigInt(degree-k)/BigInt(k+1);
    }
  }
  for(const [key,value] of result) if(!value) result.delete(key);
  return result;
}
function sweepDifference(n,rightExteriorOnly) {
  const before=Array.from({length:n-3},(_,i)=>i);
  const after=before.concat(n-3);
  return normalizeDifference(effectivePermanent(n,before,rightExteriorOnly),
                             effectivePermanent(n,after,rightExteriorOnly));
}
const expected=new Map([[0,345],[X,384],[Y,888],[Z,204],[X+Y,360],[2*Y,900],
                        [Y+Z,360],[DELTA,288],[X+DELTA,648]]);
const four=sweepDifference(4,false);
if(four.size!==expected.size || Array.from(expected).some(([k,v])=>four.get(k)!==BigInt(v))) {
  throw Error("four-site identity failed");
}
const results=[];
for(let n=3;n<=13;++n) {
  const gain=sweepDifference(n,true);
  if(Array.from(gain.values()).some(v=>v<0n)) throw Error("negative coefficient at "+n);
  results.push({n,positiveTerms:gain.size});
}
console.log(JSON.stringify({fourSiteIdentity:true,rightExteriorSweep:results},null,2));
