'use strict';
function emit(f,parts){
 const id=String(f.idx).padStart(4,'0'),fam='Erdos132.ConicGram.Cases.f'+id,c='Erdos132.ConicGram.Cases.c'+id,
  roots='Erdos132.ConicParameterCover.F'+id,reg='Erdos132.ConicFiber.Registered'+id,bank='Erdos132.ConicGeneric.Bank'+id,
  tab='Erdos132.ConicGeneric.Four'+id,all='Erdos132.ConicForest.Registered'+id,loc='Erdos132.ConicGeneric.Locations'+id,
  ns='Erdos132.ConicTwelve.Final'+id,code=i=>String(i).padStart(3,'0');
 const source=['import ConicNonrigidTwelve','import OriginalSevenPinTwelveJoin','import PhysicalConicObserverCases',
  'import ConicFamilyPhysicalCover'+id,'import ConicGenericFour'+id,'import ConicExceptionalPhysical'+id,'',
  'set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+ns,
  'open Erdos132.ConicFiber (provides provided)','open Erdos132.ConicParameterCover (Packet certified)',
  'open Erdos132.ObserverPatterns (NoCappedTwelve)','open Erdos132.ConicTwelve','',
  'def factors : List Packet := ['+parts.map((_,i)=>roots+'.p'+code(i)).join(',')+']','',
  'private def supports (g : Packet) : Prop := certified g=true ∧ ∃ models : List Erdos132.ConicFiber.Model,',
  '  Erdos132.ConicFiber.complete g models=true ∧ (∀ m∈models,Erdos132.ConicFiber.signedPins '+c+' m.fiber=true) ∧',
  '    ∀ m∈models,NoCappedTwelve ⟨'+fam+'.sourceWord,m.fiber.centers⟩',''];
 const fact=[];
 for(const [i] of parts.entries()){
  const n=code(i),row=reg+'.r'+n,k='p'+n;source.push('private theorem '+k+' : supports '+roots+'.p'+n+' :=',
    '  ⟨'+roots+'.p'+n+'_covered,'+row+','+row+'_aligned,',
    '    provided _ _ '+row+'_signed,provided _ _ '+row+'_physical⟩','');fact.push(k);
 }
 source.push('private theorem supported : provides supports factors := ⟨'+fact.join(',')+',True.intro⟩','',
  'theorem twelve (P : Erdos132.GramProjection.Packet) (word : P.word='+fam+'.sourceWord) :',
  '    Erdos132.PhysicalSevenJoin.NoTwelveWithCore P := by',
  '  intro sites radii s m pos distinct _ core small seen symm edges maximum attained cap',
  '  rw [word] at core cap',
  '  exact original_nonrigid_twelve '+fam+' '+c+' factors '+tab+'.packet '+bank+'.witnesses '+bank+'.rows',
  '    Erdos132.ConicGram.Cases.f'+id+'_all_observers (by decide) '+tab+'.noFour '+bank+'.graded',
  '    '+loc+'.verified '+all+'.allPhysical (provided _ _ supported)',
  '    sites radii s m pos distinct core small seen symm edges maximum attained cap',
  '','end '+ns,'#print axioms '+ns+'.twelve','');return source.join('\n');
}
module.exports=emit;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
 G=read('seven-five-generic-conic-closure.json'),SP=read('seven-five-special-conic-closure.json'),cover=require('./certify-all-real-conic-parameters.js'),out=process.argv[2];
 if(!out)throw Error('output directory required');fs.mkdirSync(out,{recursive:true});let total=0;for(const f of G){const roots=cover(f,SP.find(z=>z.idx===f.idx));
  total+=roots.length;fs.writeFileSync(path.join(out,'ConicFinalOriginal'+String(f.idx).padStart(4,'0')+'.lean'),emit(f,roots));}
 if(total!==173)throw Error('missing factor');console.log(JSON.stringify({families:G.length,realParameterCertificates:total}));
}
