'use strict';
const {repeatKernel}=require('./five-circular-eight-three-repeated-projection.js'),{geometry,grade}=require('./five-circular-eight-three-repeated-physical.js'),{gradeTrace}=require('./five-circular-eight-three-fixed-bernstein.js'),{exactTails}=require('./five-circular-eight-three-fixed-exact-tails.js');
const {squarefreeSecondAngle}=require('./five-circular-squarefree-second-angle.js');
const {primitiveZ,divZ,gcdZ}=require('./six-higher-model-nine-projection.js'),{isolates}=require('./six-higher-model-nine-real-census.js');
function supports(rows){const list=[];for(const r of rows){if(r.wild||r.polys==null)throw Error('unresolved angle curve');for(const a of r.polys){let p=primitiveZ(a.map(BigInt));for(let j=0,N=list.length;j<N&&p.length>1;j++){const g=gcdZ(list[j],p);if(g.length<2)continue;const quotient=divZ(list[j],g);if(quotient.length>1){list[j]=quotient;list.push(g);}p=divZ(p,g);}if(p.length>1)list.push(p);}}
 const hosts=[];for(const p of list){const realRoots=isolates(p).map(t=>t.map(String));if(!realRoots.length)continue;const recordIds=rows.filter(r=>r.polys.some(t=>divZ(t.map(BigInt),p)!==null)).map(r=>r.id);hosts.push({poly:p.map(String),recordIds,realRoots});}
 return {rawRecords:rows.length,rawProjectionPolynomials:rows.reduce((n,r)=>n+r.polys.length,0),coprimeParts:list.length,supports:hosts};}
function bank(){const B=repeatKernel(),cache=new Map();function norm(id){if(cache.has(id))return cache.get(id);const M=squarefreeSecondAngle(B.seed(id));cache.set(id,M);return M;}return {B,norm};}
function direct(b,r,index){return gradeTrace(b,r,index,37,3000,null,geometry);}
function exact(b,r,d){return exactTails(b.B,r,d,grade);}
module.exports={supports,bank,direct,exact};
