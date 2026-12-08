'use strict';
function emit(row,diagram,cover){
 const list=(vs,to=String)=>'['+vs.map(to).join(',')+']',p=a=>list(a),reduce=v=>{
  const rs=v.parts.map(a=>'⟨'+[p(a.factor),a.blocker,p(a.quotient)].join(',')+'⟩');return '⟨'+[p(v.p),String(v.scaleFactor),list(rs),'[]','[1]'].join(',')+'⟩';
 };
 const ix=String(row.idx).padStart(4,'0'),ns='Erdos132.ConicGeneric.F'+ix,root='Erdos132.ConicParameterCover.F'+ix,
  c='Erdos132.ConicGram.Cases.c'+ix,blockers='(Erdos132.ConicForest.badList '+c+' ++ '+list(cover.map((_,i)=>root+'.p'+String(i).padStart(3,'0')+'.p'))+')';
 const lines=['import ConicObserverPruningInputs','import ConicPolynomialReduction','import PhysicalConicCoordinatePackets','import ConicParameterRoots'+ix,'',
  'set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.ConicReduction','','def excluded : List (List Int) := '+blockers,''];
 const entries=[];
 row.result.forEach((r,i)=>{const k='w'+String(i).padStart(3,'0');lines.push('def '+k+' : Reduction := '+reduce(r.guard));entries.push(k);});
 row.conflicts.forEach((r,i)=>{const k='pair'+String(i).padStart(3,'0');lines.push('def '+k+' : Reduction := '+reduce(r.guard));entries.push(k);});
 lines.push('','def records : List Reduction := '+list(entries),'','theorem every_guard : records.all (valid excluded)=true := by decide',
  '','end '+ns,'#print axioms '+ns+'.every_guard','');return lines.join('\n');
}
module.exports=emit;
if(require.main===module){
 const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  certify=require('./certify-generic-conic-locations.js'),audit=require('./audit-conic-generic-locations.js'),cover=require('./certify-all-real-conic-parameters.js'),F=read('seven-five-family-conics.json'),
  g=read('seven-five-generic-conic-closure.json'),sp=read('seven-five-special-conic-closure.json'),charts=read('seven-five-conic-stars.json'),out=process.argv[2];fs.mkdirSync(out,{recursive:true});let checks=0;
 for(const f of F){const d=charts.find(q=>q.idx===f.idx),factors=cover(g.find(q=>q.idx===f.idx),sp.find(q=>q.idx===f.idx)),r=certify(f,d,factors,audit);
   fs.writeFileSync(path.join(out,'ConicGenericGuards'+String(f.idx).padStart(4,'0')+'.lean'),emit(r,d,factors));checks+=r.result.length+r.conflicts.length;}
 console.log(JSON.stringify({families:F.length,checks}));
}
