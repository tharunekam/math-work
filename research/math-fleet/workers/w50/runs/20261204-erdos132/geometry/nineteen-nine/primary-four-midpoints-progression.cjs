'use strict';
const G=require('../verify_eight_seven_chords.js');
function axial(){
 const off=G.offaxisCircleFamily(2,4,[],G.circleField(2),8,null,2,true);
 if(off.polynomials.length)throw Error('off-axis parameter requires grading');
 const R=G.circleField(4),results=[],classes=[];
 for(let axis=0;axis<=6;axis++)for(let phase=0;phase<2;phase++){
  const r=G.axialCircleFamily(2,4,[],axis,phase,R,8,true,2);if(!r)continue;
  classes.push({axis,phase,seeds:r.seeds,records:r.records.length,generic:r.records.filter(v=>!v.p).length});
  results.push(...r.records.map(v=>({...v,axis,phase})));
 }
 if(results.some(v=>!v.p))throw Error('generic axial site requires independent treatment');
 const a=G.candidatesAtAtoms({results},R);
 const fields=G.extendRootAtoms({h:2,k:4,miss:[],a,paletteMax:9,orderCap:14},R);
 return {off,classes,distinctAtoms:a.length,fields};
}
if(require.main===module)process.stdout.write(JSON.stringify(axial(),null,2)+'\n');
module.exports={axial};
