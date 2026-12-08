'use strict';
const {list}=require('./swapping-axis-angles.js'),G=require('./swapping-axis-calibrated.js'),T=require('./swapping-axis-terminal.js'),A=require('./three-old-axis-check.js');
function execute(result=list()){
 const {roots,...summary}=result,pass=[],hist={};
 for(const q of roots){
   const z=G.prepare(q),r=G.five(z);hist[r.best]=(hist[r.best]||0)+1;
   if(!r.count)continue;
   const cs=G.coloring(z),sets=[...new Set(r.sets.map(z=>z.colors.join(',')))],ex=[];
   if(q.f!=='-1,5')for(const pal of sets){
     const K=pal.split(',').map(i=>cs.hull[Number(i)]),v=T.complete(z,K);
     if(v.maximum>10)throw Error('unclosed triangle seed');
     ex.push([K.length,v.start,v.extra,v.maximum]);
   }
   pass.push({f:q.f,l:q.l,five:r.count,palettes:sets.length,extension:ex});
 }
 return {...summary,distinctAngles:roots.length,axisOnly:A.verify(),hist,pass};
}
module.exports={execute};
if(require.main===module){
 const z=execute();if(JSON.stringify(z)!==JSON.stringify(require('./two-fresh-receipt.json')))throw Error('changed exact triangle receipt');
 console.log(JSON.stringify(z));
}
