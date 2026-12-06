"use strict";
const assert=require('node:assert/strict');
const factor=require('./boundary-minors');
const rows=require('./corner-vertices');
function run(k){
 if(k!==3&&k!==4)throw Error('this certificate is pinned to K=3 or K=4');
 const identity=Array.from({length:k},(_,i)=>i),m=2*k;
 const cases=factor.census(k,2*m);
 let compared=0,worst=0n;const r=rows.checked(k);
 assert.equal(r.negative,0);assert.equal(r.badVertices,0);
 for(const detail of r.details){assert(BigInt(detail.constantBoundary)>0n);for(const d of detail.small)assert(BigInt(d)>0n);}
 for(let T=0;T<=2*m;T++){
  const X=rows.setup(k,T),ref=rows.residuals(X,identity);
  for(const [word,values] of cases){const v=rows.residuals(X,Array.from(word,Number));
   for(let p=0;p<=m;p++)for(let j=0;j<v[p].length;j++){const d=v[p][j]-ref[p][j];assert.equal(d,values[p][j][T]);compared++;if(d<worst)worst=d;}}
 }
 assert.equal(worst,0n);
 return {k,nonidentity:r.permutations,vertexPolynomials:r.polynomials,NewtonCoefficients:r.coefficients,
         zeroNewtonCoefficients:r.zeros,negativeNewtonCoefficients:r.negative,crossCheckedValues:compared,
         minimumBoundaryConstant:r.details.reduce((z,d)=>z===null||BigInt(d.constantBoundary)<z?BigInt(d.constantBoundary):z,null).toString(),
         directSmallStrict:r.details.every(d=>d.small.every(x=>BigInt(x)>0n))};
}
module.exports={run};
if(require.main===module)for(const k of [3,4])console.log(JSON.stringify(run(k)));