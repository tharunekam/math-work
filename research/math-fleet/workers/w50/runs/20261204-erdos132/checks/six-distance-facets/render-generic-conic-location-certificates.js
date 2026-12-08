'use strict';
function emit(r){
 const id=String(r.idx).padStart(4,'0'),ns='Erdos132.ConicGeneric.Locations'+id,c='Erdos132.ConicGram.Cases.c'+id,
  list=a=>'['+a.join(',')+']',code=w=>[...w].reduce((a,h,i)=>a+Number(h)*6**i,0),source=['import ConicGenericLocationCore','import PhysicalConicCoordinatePackets','',
   'set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.ConicGeneric',''];
 const names=[];
 for(const [i,v] of r.result.entries()){
  const name='e'+String(i).padStart(3,'0'),pin=v.word.indexOf('5'),chart='⟨'+[code(v.word),...v.pins,list(v.det),list(v.x),list(v.y)].join(',')+'⟩',
    fate=v.repeated===-1?'.zero '+pin:v.repeated!==null?'.duplicate '+pin+' '+v.repeated:pin<0?'.onlyOld':'.candidate '+pin;
  source.push('def '+name+' : Entry := ⟨'+chart+','+fate+'⟩');names.push(name);
 }
 source.push('','def sites : List Entry := '+list(names),'','theorem verified : sites.all (entryOK '+c+')=true := by decide',
   '','end '+ns,'#print axioms '+ns+'.verified','');return source.join('\n');
}
module.exports=emit;
if(require.main===module){
 const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  certify=require('./certify-generic-conic-locations.js'),audit=require('./audit-conic-generic-locations.js'),cover=require('./certify-all-real-conic-parameters.js'),F=read('seven-five-family-conics.json'),
  g=read('seven-five-generic-conic-closure.json'),sp=read('seven-five-special-conic-closure.json'),charts=read('seven-five-conic-stars.json'),out=process.argv[2];fs.mkdirSync(out,{recursive:true});let count=0;
 for(const f of F){const d=charts.find(q=>q.idx===f.idx),special=cover(g.find(q=>q.idx===f.idx),sp.find(q=>q.idx===f.idx)),r=certify(f,d,special,audit);
   fs.writeFileSync(path.join(out,'ConicGenericLocations'+String(f.idx).padStart(4,'0')+'.lean'),emit(r));count+=r.result.length;}
 console.log(JSON.stringify({families:F.length,spokeWords:count}));
}
