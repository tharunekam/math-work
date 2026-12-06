"use strict";
const assert=require('node:assert/strict');
const factor=require('./boundary-minors');
const rows=require('./corner-vertices');
function check(k,part,parts){
 const r=rows.checked(k,part,parts);
 assert.equal(r.negative,0);assert.equal(r.badVertices,0);
 for(const item of r.details){assert(BigInt(item.constantBoundary)>0n);for(const value of item.small)assert(BigInt(value)>0n);}
 let compared=0;const m=2*k,ps=rows.permute(k).filter(p=>p.some((x,i)=>x!==i)).filter((_,i)=>i%parts===part);
 const zero=Array.from({length:k},(_,i)=>i);
 for(let T=0;T<=2*m;T++){
  const selected=ps.filter(p=>p.reduce((acc,q)=>31*acc+q+1,0)%(2*m+1)===T);if(!selected.length)continue;
  const G=factor.workspace(k,T),F=rows.setup(k,T),first=factor.boundaryMinors(G,zero),other=rows.residuals(F,zero);
  for(const p of selected){const a=factor.vertices(G,first,factor.boundaryMinors(G,p)),b=rows.residuals(F,p);
   for(let i=0;i<=m;i++)for(let j=0;j<b[i].length;j++){assert.equal(a[i][j],b[i][j]-other[i][j]);compared++;}}
 }
 return {k,part,parts,nonidentity:r.permutations,polynomials:r.polynomials,coefficients:r.coefficients,zeros:r.zeros,
         negative:r.negative,directSmallStrict:true,independentVertexValues:compared};
}
module.exports={check};if(require.main===module){const [k,part='0',parts='1']=process.argv.slice(2);console.log(JSON.stringify(check(Number(k),Number(part),Number(parts))));}
