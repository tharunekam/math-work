'use strict';
const H=require('./bisector-system.js'),G=require('./antipodal-grade.js'),Drop=require('./bisector-drop.js'),Special=require('./bisector-drop-grade.js'),Family=require('./bisector-generic.js');
function execute(){
 const r=H.splitCases(),full=[],families=[];let realRoots=0;
 for(const [i,x] of r.fulls.entries()){
  if(!x.F.length){families.push(Family.grade(x));continue}
  for(const q of G.realRoots(x.F)){realRoots++;const z=G.gradeSeed(x,q);if(z)full.push([i,q.l,z.colors,z.upper]);}
 }
 const drops=Drop.all(),singular=drops.flatMap((x,i)=>Special.grade(x).map(z=>[i,z.lambda,z.free,z.k,z.cap]));
 const maxFull=Math.max(...full.map(z=>z[3])),maxSingular=Math.max(...singular.map(z=>z[4]));
 if(maxFull>10||maxSingular>10||families.some(f=>f.base>10||f.exceptional.some(z=>z.upper>10)))throw Error('unclosed antipodal bisector');
 return {fullCases:r.fulls.length,realRoots,physical:full.length,byColors:full.reduce((d,r)=>(d[r[2]]=(d[r[2]]||0)+1,d),{}),maxFull,dropCharts:drops.length,physicalDrop:singular.length,maxSingular,families};
}
module.exports={execute};
if(require.main===module){
 const r=execute();if(JSON.stringify(r)!==JSON.stringify(require('./bisector-receipt.json')))throw Error('changed receipt');
 console.log(JSON.stringify(r));
}
