"use strict";

// At non-hole sites, a mask describes the occupied columns in the four
// positions i-2,...,i+1 before row i is processed. Bit 4 is the new column.
function masks(k) {
  return Array.from({length:16},(_,j)=>j)
    .filter(j=>j.toString(2).replace(/0/g,"").length===k);
}
function ordinary(a,b,k) {
  const list=masks(k), T=list.map(()=>list.map(()=>0n));
  for(let i=0;i<list.length;i++) {
    for(const [j,weight] of [[0,b],[1,a],[3,a],[4,b]]) {
      const m=list[i], bit=1<<j;
      if((m&bit) || !((m|bit)&1)) continue;
      const next=list.indexOf((m|bit)>>1);
      T[i][next]+=BigInt(weight);
    }
  }
  return T;
}
function multiply(A,B) {
  return A.map(row=>B[0].map((_,j)=>row.reduce((s,c,h)=>s+c*B[h][j],0n)));
}
function apply(A,v) {
  return A.map(row=>row.reduce((s,c,h)=>s+c*BigInt(v[h]),0n));
}
function check(){
  const plus=ordinary(2,1,2), base=ordinary(1,2,2);
  const naturalVectors=[[1],[6,5,4,3],[93,114,66,74,81,47],[4,3,4,3],[1]];
  for(let k=0;k<=4;k++) {
    const v=naturalVectors[k], out=apply(ordinary(1,2,k),v);
    if(out.some((x,j)=>50n*x>141n*BigInt(v[j]))) throw Error("upper vector "+k);
  }
  const v=[142,150,49,110,52,17], lower=apply(plus,v);
  if(lower.some((x,j)=>25n*x<72n*BigInt(v[j])))throw Error("lower vector");
  let reach=[1n,0n,0n,0n,0n,0n];
  for(let i=0;i<4;i++)reach=apply(plus,reach);
  if(reach.some((x,j)=>7n*x<BigInt(v[j])))throw Error("four-step lower");
  if(4n*142n*25n**4n<7n*72n**4n)throw Error("leading constant");
  if(48n**34n<=2n*47n**34n)throw Error("exponential comparison");
  if(4*72*36>=512*25)throw Error("entropy constant");
  if((2048-35*34)*84<=34*2048)throw Error("entropy exponent");
  let A=plus,B=base,before=[],lastBad=0;
  for(let n=1;n<=182;n++){
    const bad=A.some((row,i)=>row.some((x,j)=>x<B[i][j]));
    if(bad)lastBad=n;
    const d=A[0][0]-B[0][0];
    if(n<91 && d<0n)throw Error("small order "+n);
    if(n<91 && d===0n)before.push(n);
    if(n>=91 && bad)throw Error("power block "+n);
    if(n>=91 && A.some((r,i)=>r.some((x,j)=>x<=B[i][j])))throw Error("strict power block");
    A=multiply(A,plus);B=multiply(B,base);
  }
  return {firstBlock:91,lastBlock:182,lastPowerWithFailure:lastBad,
    shortOnlyTiesBelow91:before,upper:[141,50],lower:[72,25],
    lowerInitial:reach.map(String)};
}
module.exports={ordinary,check};
if(require.main===module)console.log(JSON.stringify(check()));
