'use strict';
const {S,int,isolates,times,over}=require('../six-higher-model-nine-real-census.js');
const {zmul,zadd,quadrant}=require('../six-higher-model-one-real-intervals.js');
const {gradeOne,phase}=require('./fixed-physical.js');
const {records}=require('./residue-scan.js');
function sweep(qual,bank,maxDepth=15){
 const m=qual.model,k=[10,6][m],B=records(m),h=qual.h.map(BigInt),rootBoxes=isolates(h),out=[],allowed=qual.retainedFactorIds??bank.factors.map((_,i)=>i);
 if(!qual.retainedRecordGroups?.length&&qual.retainedRecordGroups!==null)return {h:qual.h,emptyByPrimes:true,roots:[],tails:[]};
 const groups=qual.retainedRecordGroups?.map(s=>new Set(s)),zero=int(0),origin=[zero,zero],I=[int(1),zero],nz=z=>!over(z[0],zero)||!over(z[1],zero),tails=[];
 for(const [i,T] of rootBoxes.entries()){
  const U=phase(T),up=[I],polys=allowed.map(id=>{const r=bank.factors[id],C=[];for(const [a,b,c] of r.poly){while(up.length<=a)up.push(zmul(up.at(-1),U));const t=int(BigInt(c));C[b]=zadd(C[b]||origin,up[a].map(x=>times(x,t)));}return {id,C:Array.from(C,v=>v||origin),ids:r.ids};});
  const log={firstRoot:T.map(String),cells:0,recordCuts:0,physicalCuts:0,maximumPhysicalCut:0,remaining:0};
  function walk(q,lo,hi,depth,rows){
   log.cells++;const V=quadrant(lo,hi,q),rest=[];
   for(const row of rows){let z=row.C.at(-1);for(let j=row.C.length-2;j>=0;j--)z=zadd(zmul(z,V),row.C[j]);if(!nz(z))rest.push(row);}
   const pool=new Set(rest.flatMap(p=>p.ids)),sets=groups?groups.map(g=>[...pool].filter(id=>g.has(id))).filter(x=>x.length>=k):pool.size>=k?[[...pool]]:[];
   if(!sets.length){log.recordCuts++;return;}if(depth>=3){let upper=0;for(const s of sets){upper=Math.max(upper,gradeOne(m,B,U,V,s).upper);if(upper>=17)break;}if(upper<17){log.physicalCuts++;log.maximumPhysicalCut=Math.max(log.maximumPhysicalCut,upper);return;}}
   if(depth===maxDepth){log.remaining++;tails.push({i,q,lo:String(lo),hi:String(hi),components:rest.map(p=>p.id),ids:[...new Set(sets.flat())].sort((a,b)=>a-b)});return;}
   const mid=(lo+hi)>>1n;walk(q,lo,mid,depth+1,rest);walk(q,mid,hi,depth+1,rest);
  }
  for(let q=0;q<4;q++)walk(q,0n,S,0,polys);out.push(log);
 }
 return {model:m,h:qual.h,depth:maxDepth,roots:out,tails};
}
module.exports={sweep};
if(require.main===module){const fs=require('fs'),[input,depth,out]=process.argv.slice(2),q=JSON.parse(fs.readFileSync(input)),r=sweep(q,require('./factors-'+q.model+'.json'),Number(depth));fs.writeFileSync(out,JSON.stringify(r)+'\n');}
