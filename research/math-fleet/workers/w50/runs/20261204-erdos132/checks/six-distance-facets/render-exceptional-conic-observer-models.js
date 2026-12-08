'use strict';
function render(fam,certificate,special,models,cover,signed=false){
 const id=String(fam).padStart(4,'0'),ranges=cover(certificate,special),records=[],rows=[];
 const c='Erdos132.ConicGram.Cases.c'+id,scope='Erdos132.ConicFiber.'+(signed?'SignedF':'F')+id, predicate=signed?'signedPins':'valid', prop=signed?'_signed':'_contained';
 const source=['import PhysicalConicCoordinatePackets','import '+(signed?'ConicQuadraticPinSigns':'ConicFiberCoordinateCore'),'import ConicParameterRoots'+id,'',
  'set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+scope,'open Erdos132.ConicFiber',''];
 const labels=[];
 for(const [pi,p] of ranges.entries())for(const [ci,b] of p.cells.entries()){
  if(b.root<0)continue;
  const ordinal=special.roots.findIndex(r=>r.root===b.root&&r.factor.join()===p.factor.join()),original=special.roots[ordinal];
  if(!original)throw Error('unidentified real root');
  const target=models.findIndex(m=>m.family==='conic'&&m.idx===fam&&m.ordinal===ordinal);if(target<0||JSON.stringify(models[target].xy)!==JSON.stringify(original.xy))throw Error('physical observer seed mismatch');
  const key='m'+String(target).padStart(4,'0'),root='Erdos132.ConicParameterCover.F'+id+'.p'+String(pi).padStart(3,'0');
  source.push('def '+key+' : Fiber :=','  ⟨'+[p.den,b.lo,b.hi,'['+original.xy.map(x=>'('+x.join(',')+')').join(',')+']'].join(',')+'⟩','',
    'theorem '+key+prop+' : '+predicate+' '+c+' '+key+'=true := by decide','',
    'theorem '+key+'_interval : '+root+'.intervals['+ci+']?.map (fun b=>(b.lo,b.hi,b.bay,b.sign,b.root)) = some ('+key+'.lo,'+key+'.hi,true,0,'+b.root+') ∧ '+key+'.D='+root+'.den := by decide','');
  labels.push(key+prop,key+'_interval');records.push({target,ordinal,factor:pi,cell:ci,root:b.root});rows.push([pi,ci,target]);
 }
 if(new Set(rows.map(r=>r[2])).size!==special.roots.length)throw Error('missing physical observer seed');
 source.push('end '+scope,...labels.map(v=>'#print axioms '+scope+'.'+v),'');
 return {source:source.join('\n'),records};
}
module.exports=render;
if(require.main===module){
 const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),cover=require('./certify-all-real-conic-parameters.js'),
   Fs=read('seven-five-generic-conic-closure.json'),special=read('seven-five-special-conic-closure.json'),models=read('seven-physical-observer-inputs.json'),out=process.argv[2],signed=process.argv.includes('--signed');
 if(!out)throw Error('missing output');fs.mkdirSync(out,{recursive:true});const manifests=[];
 for(const f of Fs){const id=String(f.idx).padStart(4,'0'),{source,records}=render(f.idx,f,special.find(v=>v.idx===f.idx),models,cover,signed);
   fs.writeFileSync(path.join(out,(signed?'ConicSignedPinModels':'ConicFiberModels')+id+'.lean'),source);manifests.push({idx:f.idx,records});}
 fs.writeFileSync(path.join(out,'parameter-to-observer.json'),JSON.stringify(manifests)+'\n');console.log(JSON.stringify({families:manifests.length,physicalBoxes:manifests.reduce((n,m)=>n+m.records.length,0)}));
}

