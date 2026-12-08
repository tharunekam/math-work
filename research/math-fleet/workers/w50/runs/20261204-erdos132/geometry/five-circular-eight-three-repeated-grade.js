'use strict';
const {repeatKernel}=require('./five-circular-eight-three-repeated-projection.js'),{geometry,grade}=require('./five-circular-eight-three-repeated-physical.js'),{gradeTrace}=require('./five-circular-eight-three-fixed-bernstein.js'),{exactTails}=require('./five-circular-eight-three-fixed-exact-tails.js');
const {primitiveZ,divZ,gcdZ}=require('./six-higher-model-nine-projection.js'),{isolates}=require('./six-higher-model-nine-real-census.js'),{gcdV}=require('./six-higher-model-one-reflected-spokes.js'),{divRows}=require('./six-higher-model-three-step-projection.js');
function supports(rows){const list=[];for(const r of rows){if(r.wild||r.polys==null)throw Error('unresolved angle curve');for(const a of r.polys){let p=primitiveZ(a.map(BigInt));for(let j=0,N=list.length;j<N&&p.length>1;j++){const g=gcdZ(list[j],p);if(g.length<2)continue;const quotient=divZ(list[j],g);if(quotient.length>1){list[j]=quotient;list.push(g);}p=divZ(p,g);}if(p.length>1)list.push(p);}}
 const hosts=[];for(const p of list){const realRoots=isolates(p).map(t=>t.map(String));if(!realRoots.length)continue;const recordIds=rows.filter(r=>r.polys.some(t=>divZ(t.map(BigInt),p)!==null)).map(r=>r.id);hosts.push({poly:p.map(String),recordIds,realRoots});}
 return {rawRecords:rows.length,rawProjectionPolynomials:rows.reduce((n,r)=>n+r.polys.length,0),coprimeParts:list.length,supports:hosts};}
function bank(){const B=repeatKernel(),cache=new Map();function norm(id){if(cache.has(id))return cache.get(id);let M=B.seed(id);if(M.length>1){const deriv=M.slice(1).map((p,j)=>p.map(c=>c*BigInt(j+1))),g=gcdV(M,deriv);if(g.length>1){M=divRows(M,g);if(!M)throw Error('inexact norm division');}}cache.set(id,M);return M;}return {B,norm};}
function direct(b,r,index){return gradeTrace(b,r,index,37,3000,null,geometry);}
function exact(b,r,d){return exactTails(b.B,r,d,grade);}
module.exports={supports,bank,direct,exact};
