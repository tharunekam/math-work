'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const pid=(n,w)=>String(n).padStart(w,'0');
function conjunction(terms){return terms.length?'⟨'+terms.join(',')+',True.intro⟩':'True.intro';}
function emit(factorRows,family,models,rootCatalog){
 const id=pid(family.idx,4),ns='Erdos132.ConicFiber.Registered'+id,f='Erdos132.ConicGram.Cases.f'+id,c='Erdos132.ConicGram.Cases.c'+id,
   root='Erdos132.ConicParameterCover.F'+id,model='Erdos132.ConicFiber.SignedF'+id,all=Array.from({length:rootCatalog.length},()=>[]);
 for(const r of factorRows){
  const q=rootCatalog[r.factor].cells[r.cell],original=models[r.target];
  if(!q||q.root!==r.root||original.family!=='conic'||original.idx!==family.idx||original.ordinal!==r.ordinal)throw Error('physical seed registration mismatch');
  all[r.factor].push(r);
 }
 const base=['import ConicExceptionalRegistry','import ConicSignedPinModels'+id,'','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+ns,'open Erdos132.ConicFiber',''];
 const joins=['import ConicExceptionalRegistry'+id,...factorRows.map(r=>'import PhysicalObserverComplete'+pid(r.target,4)),
  '','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.ConicFiber','open Erdos132.ObserverPatterns (NoCappedTwelve)',''];
 const ax=[],jAx=[];
 for(const [n,rows] of all.entries()){
  const k='r'+pid(n,3),p=root+'.p'+pid(n,3),boxes=rows.map(r=>'⟨'+r.target+','+model+'.m'+pid(r.target,4)+'⟩');
  base.push('def '+k+' : List Model := ['+boxes.join(',')+']',
    'theorem '+k+'_aligned : complete '+p+' '+k+'=true := by decide',
    'theorem '+k+'_signed : provides (fun m=>signedPins '+c+' m.fiber=true) '+k+' :=',
    '  '+conjunction(rows.map(r=>model+'.m'+pid(r.target,4)+'_signed')),'');ax.push(k+'_aligned',k+'_signed');
  joins.push('theorem '+k+'_physical : provides (fun m=>NoCappedTwelve ⟨'+f+'.sourceWord,m.fiber.centers⟩) '+k+' :=',
    '  '+conjunction(rows.map(r=>'Erdos132.ObserverPatterns.CompleteCases.physical_'+pid(r.target,4))),'');jAx.push(k+'_physical');
 }
 base.push('end '+ns,...ax.map(k=>'#print axioms '+ns+'.'+k),'');
 joins.push('end '+ns,...jAx.map(k=>'#print axioms '+ns+'.'+k),'');
 return {base:base.join('\n'),joins:joins.join('\n')};
}
module.exports=emit;
if(require.main===module){
 const out=process.argv[2];if(!out)throw Error('output directory required');
 const roots=JSON.parse(fs.readFileSync(path.join(out,'parameter-to-observer.json'),'utf8')),
  generic=read('seven-five-generic-conic-closure.json'),models=read('seven-physical-observer-inputs.json'),special=read('seven-five-special-conic-closure.json'),
  cover=require('./certify-all-real-conic-parameters.js');let factors=0,boxes=0;
 for(const family of generic){const id=pid(family.idx,4),m=roots.find(t=>t.idx===family.idx),catalog=cover(family,special.find(t=>t.idx===family.idx));
  const {base,joins}=emit(m.records,family,models,catalog);factors+=catalog.length;boxes+=m.records.length;
  fs.writeFileSync(path.join(out,'ConicExceptionalRegistry'+id+'.lean'),base);
  fs.writeFileSync(path.join(out,'ConicExceptionalPhysical'+id+'.lean'),joins);}
 if(factors!==173||boxes!==232)throw Error('incomplete registry');
 console.log(JSON.stringify({factors,boxes,actualOriginalPhysicalModels:boxes}));
}
