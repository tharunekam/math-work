'use strict';
const {observerPool,gradeExtensions,metricDistance}=require('../../twelve-core-extensions/quadratic-observers.js');
function gradeCore(core){
 const {pins,candidates,old,pool}=observerPool(core,9);
 const distance=metricDistance(core.form||[1,1,1]);
 // A single such added point gives the already settled nine-site six-distance core.
 const surviving=candidates.filter(p=>new Set([...old,...pins.map(q=>distance(p,q))]).size>6);
 const stats=gradeExtensions(pins,surviving,old,9,32,distance);
 return {pattern:core.pattern,solution:core.solution,pool,irrational:surviving.filter(c=>c.r!==1).length,
         candidates:candidates.length,afterNineCore:surviving.length,...stats};
}
module.exports={gradeCore};
if(require.main===module){
 const fs=require('fs'),path=require('path');
 const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'cores.json'),'utf8'));
 const lo=Number(process.argv[2]||0),hi=Number(process.argv[3]||rows.length);
 for(const c of rows.slice(lo,hi)){
  try{console.log(JSON.stringify(gradeCore(c)));}catch(e){
   if(!String(e).includes('common bisector needs separate grading'))throw e;
   console.log(JSON.stringify({pattern:c.pattern,solution:c.solution,axis:true}));
  }
 }
}
