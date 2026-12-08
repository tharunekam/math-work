'use strict';
function emit(row){
 const id=String(row.idx).padStart(4,'0'),ns='Erdos132.ConicGeneric.Four'+id,guards='Erdos132.ConicGeneric.F'+id,loc='Erdos132.ConicGeneric.Locations'+id,
   c='Erdos132.ConicGram.Cases.c'+id,list=a=>'['+a.join(',')+']',num=i=>String(i).padStart(3,'0'),
   viable=row.result.filter(r=>r.repeated===null),index=new Map(viable.map((v,i)=>[v.word,i]));
 const pairs=row.conflicts.map(p=>{if(!index.has(p.a)||!index.has(p.b))throw Error('invalid measured location');return '('+index.get(p.a)+','+index.get(p.b)+')'});
 return ['import ConicGenericFourPoints','import ConicGenericGuards'+id,'import ConicGenericLocations'+id,'','set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.ConicGeneric','',
  'def packet : Group :=','  ⟨'+[loc+'.sites',list(row.result.map((_,i)=>guards+'.w'+num(i))),list(pairs),list(row.conflicts.map((_,i)=>guards+'.pair'+num(i)))].join(',')+'⟩','',
  'theorem noFour : checked '+c+' '+guards+'.excluded packet := by decide','','end '+ns,'#print axioms '+ns+'.noFour',''].join('\n');
}
module.exports=emit;
if(require.main===module){
 const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),check=require('./certify-generic-conic-locations.js'),
  audit=require('./audit-conic-generic-locations.js'),cover=require('./certify-all-real-conic-parameters.js'),F=read('seven-five-family-conics.json'),
  g=read('seven-five-generic-conic-closure.json'),sp=read('seven-five-special-conic-closure.json'),charts=read('seven-five-conic-stars.json'),out=process.argv[2];fs.mkdirSync(out,{recursive:true});
 for(const f of F){const c=charts.find(q=>q.idx===f.idx),s=cover(g.find(q=>q.idx===f.idx),sp.find(q=>q.idx===f.idx));fs.writeFileSync(path.join(out,'ConicGenericFour'+String(f.idx).padStart(4,'0')+'.lean'),emit(check(f,c,s,audit)));}
}
