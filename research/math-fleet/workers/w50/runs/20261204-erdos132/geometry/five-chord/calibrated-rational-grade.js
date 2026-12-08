'use strict';
const {charts}=require('./rational-seeds.js'),{parse,group}=require('./group-palettes.js'),{realRoots}=require('./sturm.js'),{grade}=require('./grade.js'),{refine}=require('./clique.js');
const {enumerate}=require('./two-old-axial.js'),{residual}=require('./generic-seven-special.js');
function run(chart){
  const rows=group(charts(chart).out),hist={},cliques=[];let maximumNonPin=0,realFibers=0;
  for(const [index,r] of rows.entries())for(const q of realRoots(parse(r.p))){
    realFibers++;const v=grade(chart,r,q);
    const cap=v.maximum>=10?refine(chart,r,q,v):v.maximum+1;
    if(v.maximum>=10)cliques.push([index,r.p,q.l,v.maximum,cap]);
    hist[cap]=(hist[cap]||0)+1;maximumNonPin=Math.max(maximumNonPin,cap);
  }
  return {paletteGroups:rows.length,realFibers,maximumNonPin,hist,cliques};
}
function generic(){
  const r=enumerate(4).generic[0],fs=residual(r);let fibers=0,maximumNonPin=0;
  for(const f of fs){const row={p:f,c:[r.den.join(',')],v:r.vals.map(p=>p.join(','))};
    for(const q of realRoots(parse(f))){fibers++;const z=grade(4,row,q);maximumNonPin=Math.max(maximumNonPin,z.maximum>=10?refine(4,row,q,z):z.maximum+1)}
  }
  return {polynomials:fs.length,fibers,maximumNonPin};
}
module.exports={run,generic};
if(require.main===module) {
  const receipt={0:run(0),4:run(4),genericAntipodal:generic()};
  const expected=require('./calibrated-rational-receipt.json');
  if(JSON.stringify(receipt)!==JSON.stringify(expected))throw Error('changed calibrated rational receipt');
  console.log(JSON.stringify(receipt));
}
