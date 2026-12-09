'use strict';
const {observerPool,metricDistance,bisectorLines}=require('../../twelve-core-extensions/quadratic-observers.js');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
function records(core){
 const lines=bisectorLines(core).filter(l=>l.pairs.length>=8-(9-core.palette.length));
 if(!lines.length||lines.some(l=>8-l.pairs.length!==9-core.palette.length))throw Error('axis has slack');
 if(8+2*lines.length>=19)throw Error('uncalibrated count insufficient');
 const {pins,candidates:fixed,old}=observerPool(core,9,true),dist=metricDistance(core.form||[1,1,1]);
 const records=[],seen=new Set();
 for(const y of fixed){
  const pts=[...pins,y],labels=[],pattern=[];
  for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){
   const d=dist(pts[i],pts[j]);if(!labels.includes(d))labels.push(d);pattern.push(labels.indexOf(d));
  }
  if(labels.length<=6)continue;
  function coefficients(s){
   const [top,bottom]=s.split('/');const c=y.r===1?['0']:['0','0'];
   for(const piece of top.split(',')){
    const [r,a]=piece.split('@');if(+r!==1&&+r!==y.r)throw Error('field coordinate');
    c[+r===1?0:1]=a+'/'+bottom;
   }return c;
  }
  const r={f:y.r===1?['0','1']:[String(-y.r),'0','1'],lengths:labels.map(coefficients)};
  const key=JSON.stringify([r,pattern]);if(seen.has(key))continue;
  seen.add(key);records.push({y,r,pattern});
 }
 return records;
}
function gradeRecord(entry){
 const {r,pattern,y}=entry;let prime=100003;
 for(let i=0;i<10;i++){const cell=candidates(pattern,r,prime);
  try{const injectivity=verifyFibers(pattern,r,cell),hist=grade(cell);
   return {y,prime:cell.p,root:cell.z,eligible:cell.nonpins.length,injectivity,hist};
  }catch(e){if(!/collapsed|collide|mismatch|singular modular divisor/.test(String(e)))throw e;prime=cell.p+1;}
 }
 throw Error('exhausted usable residues');
}
module.exports={records,gradeRecord};
if(require.main===module){
 const cores=require('./cores.json'),index=Number(process.argv[2]),core=cores.find(c=>c.pattern===index);
 const all=records(core),start=Number(process.argv[3]||0),end=Number(process.argv[4]||all.length);
 console.log(JSON.stringify(all.slice(start,end).map(gradeRecord)));
}
