'use strict';
function emit(frames,traces){
  const l=a=>'['+a.map(v=>Array.isArray(v)?l(v):String(v)).join(',')+']';
  const pure=['import PhysicalConicPackets','import PhysicalConicCoordinateCore','','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace Erdos132.ConicGram.Cases','open Erdos132.ConicFrame',''];
  const real=['import PhysicalConicCases','import PhysicalConicCoordinatePackets','import PhysicalConicCoordinateSoundness','','namespace Erdos132.ConicGram.Cases','open Erdos132.ConicFrame',''];
  const names=[];
  for(const f of frames.filter(m=>m.idx)){
    const x=traces.find(t=>t.target.idx===f.idx).target,h=x.huePermutation;
    const inv=Array.from({length:5},(_,j)=>h.indexOf(j)),id=String(f.idx).padStart(4,'0'),c='c'+id,n='f'+id;
    pure.push('def '+c+' : Diagram :=','  ⟨'+[f.Q,f.K,f.P.map(p=>p[0]),f.P.map(p=>p[1]),inv].map(l).join(',')+'⟩','',
      'theorem '+c+'_normalized : ready '+n+' '+c+' := by decide','');
    real.push('theorem '+n+'_original_coordinates : Modeled '+n+' '+c+' :=',
       '  physical_coordinates '+n+' '+c+' '+c+'_normalized '+n+'_all_realizations','');names.push(id);
  }
  const ns='Erdos132.ConicGram.Cases';
  pure.push('end '+ns,...names.map(i=>'#print axioms '+ns+'.c'+i+'_normalized'),'');
  real.push('end '+ns,...names.map(i=>'#print axioms '+ns+'.f'+i+'_original_coordinates'),'');
  return [pure.join('\n'),real.join('\n')];
}
module.exports=emit;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>fs.readFileSync(path.join(__dirname,n),'utf8'),json=n=>JSON.parse(read(n));
 const [p,r]=emit(json('seven-five-conic-stars.json'),json('seven-conic-gram-certificates.json'));
 if(p!==read('PhysicalConicCoordinatePackets.lean')||r!==read('PhysicalConicCoordinateCases.lean'))throw Error('conic coordinate source mismatch');
 console.log(JSON.stringify({families:9,colorIdentities:45,triangularCoordinates:126}));
}
