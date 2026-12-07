"use strict";

// Exhaust every finite subset and every nonzero polynomial in the listed ranges.
function checkField(p, maxDegree) {
  const terms = [];
  for (let r = 0; r <= maxDegree; r++)
    for (let i = 0; i <= r; i++) terms.push([i, r-i]);
  const pointPowers = [];
  for (let u = 0; u < p; u++) {
    for (let v = 0; v < p; v++) {
      const d = (v-u+p)%p;
      pointPowers.push(terms.map(([i,j]) => (d**i * u**j)%p));
    }
  }
  const subsets = Array.from({length:2**p}, (_, mask) =>
    Array.from({length:p}, (_,x)=>x).filter(x=>(mask>>x)&1));
  let comparisons=0, twoPositionsDegreeAtLeastTwo=0, nonemptySharpGrid=0;
  for (let code=1; code<p**terms.length; code++) {
    let z=code, degree=0;
    const coefficients=terms.map(([i,j])=>{
      const c=z%p; z=Math.floor(z/p);
      if(c) degree=Math.max(degree,i+j);
      return c;
    });
    const zero=pointPowers.map(values=>values.reduce((s,v,j)=>s+v*coefficients[j],0)%p===0);
    for (const A of subsets) {
      let gridZeros=0; const directions=new Set();
      for (const u of A) for (const v of A) if(zero[u*p+v]){
        gridZeros++;
        if(u!==v) directions.add((v-u+p)%p);
      }
      if(directions.size>gridZeros || gridZeros>degree*A.length) throw Error("bound");
      comparisons++;
      if(degree>=2) twoPositionsDegreeAtLeastTwo++;
      if(A.length&&degree>0&&gridZeros===degree*A.length) nonemptySharpGrid++;
    }
  }
  return {p,maxDegree,nonzeroPolynomials:p**terms.length-1,subsets:subsets.length,
    comparisons,twoPositionsDegreeAtLeastTwo,nonemptySharpGrid};
}
console.log(JSON.stringify([checkField(3,3),checkField(5,2)],null,2));
