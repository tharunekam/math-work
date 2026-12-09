'use strict';
const {tenWitness}=require('./seven-core-ten-witnesses.cjs');
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const {rationalFactors}=require('./heptagon-integer-factors.cjs');
const {candidates,grade}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {verifyFibers,field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
function host(pattern){
 const q=Math.max(...pattern)+1,order=Array.from({length:q},(_,j)=>j),extra=[],rounds=[];let cell;
 for(let i=0;i<12;i++){cell=alg.algebraMatrices(pattern,order,extra);if(!cell.source||!cell.target||cell.source===cell.target){rounds.push([cell.source,cell.target]);break;}
  const more=alg.extraColon(cell);rounds.push([cell.source,cell.target,more.length]);if(!more.length)break;extra.push(...more);
 }
 if(!cell.source||!cell.target)return {q,rounds,empty:'zero projective fiber'};
 if(cell.source!==cell.target)return {q,rounds,open:'cubic dimensions differ'};
 const t=alg.projectiveAlgebra(cell);if(!t.rank)return {q,rounds,empty:'all images vanish'};
 const spec=alg.spectralRecord(alg.normalizeByLargest(t)),factors=rationalFactors(pp.squarefree(spec.f.map(BigInt))).map(f=>f.map(String));return {q,rounds,rank:t.rank,spec,factors};
}
function checkField(pattern,rec,cap){
 const q=rec.lengths.length,K=field(rec.f),labels=rec.lengths.map(K.coefficients);
 if(labels.some((x,i)=>K.isZero(x)||labels.slice(0,i).some(v=>K.eq(x,v))))return {empty:'colliding labels'};
 const idx=Array.from({length:7},()=>[]);let t=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)idx[i][j]=idx[j][i]=pattern[t++];
 let dim2=false;for(let j=1;j<7;j++)for(let k=j+1;k<7;k++){const a=labels[idx[0][j]],b=labels[idx[0][k]],c=labels[idx[j][k]],s=K.sub(K.add(a,b),c);if(!K.eq(K.mul(K.four,K.mul(a,b)),K.mul(s,s)))dim2=true;}
 if(!dim2)return {empty:'seven collinear sites'};
 let p=1009;
 for(let att=0;att<35;att++){
  let c;try{c=candidates(pattern,rec,p,cap);}catch(e){if(/bad Gram placement/.test(e.message))return {empty:'inconsistent planar Gram matrix'};if(/degenerate template|singular modular divisor/.test(e.message)){p+=100;continue;}throw e;}
  if(c.freeAxes.length)return {open:'free bisector axes',prime:c.p,axes:c.freeAxes.length};
  let proof;try{proof=verifyFibers(pattern,rec,c,true);}catch(e){if(!/collid|accidental|collapse|residue mismatch/.test(e.message))throw e;p=c.p+2;continue;}
  c.nonpins=c.nonpins.filter(v=>v.fresh.length>=7-q);
  const h=grade(c,cap===7?10:19,cap),k=cap===7?10:19;return {p:c.p,z:c.z,basis:c.basis,positiveSlots:c.nonpins.length,generators:proof.checkedGenerators,
   maximumThroughTarget:Math.max(...Object.keys(h).map(Number)),atTarget:h[k]||null,...(cap===7&&h[k]?{eightSubsetTest:tenWitness(c)}:{})};
 }
 return {open:'no injective test prime in first 35 reductions'};
}
function solveRow(i,pattern,cap=7){
 const h=host(pattern);if(!h.spec)return {i,...h};
 const {q,rounds,rank,spec,factors}=h,grades=factors.map(f=>({f,...checkField(pattern,reducePalette(f,spec.polys),cap)}));
 return {i,q,rounds,rank,primitive:spec.ci,polynomial:spec.f,grades};
}
module.exports={host,checkField,solveRow};
if(require.main===module){const fs=require('node:fs'),[file,lo,hi,c]=process.argv.slice(2),P=JSON.parse(fs.readFileSync(file,'utf8')).patterns;console.log(JSON.stringify(P.slice(+lo,+hi).map((p,j)=>solveRow(+lo+j,p,+(c||7)))));}
