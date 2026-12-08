'use strict';
function emit(family,rows){
 const ix=String(family).padStart(4,'0'),ns='Erdos132.ConicParameterCover.F'+ix,list=a=>'['+a.join(',')+']';
 const ls=['import ConicParameterRootCover','','set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,'open Erdos132.ConicParameterCover',''];
 for(const [j,row] of rows.entries()){
  const id='p'+String(j).padStart(3,'0'),cell=r=>'⟨'+[r.lo,r.hi,r.root>=0?'true':'false',r.sign,Math.max(0,r.root)].join(',')+'⟩';
  ls.push('def '+id+' : Packet :=','  ⟨'+[list(row.factor),row.den,row.start,row.end,row.lower,row.upper,list(row.cells.map(cell))].join(',')+'⟩',
   'theorem '+id+'_covered : certified '+id+'=true := by decide','');
 }
 ls.push('end '+ns,...rows.map((_,j)=>'#print axioms '+ns+'.p'+String(j).padStart(3,'0')+'_covered'),'');return ls.join('\n');
}
module.exports=emit;
if(require.main===module){
 const fs=require('fs'),path=require('path'),cover=require('./certify-all-real-conic-parameters.js'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  F=read('seven-five-generic-conic-closure.json'),old=read('seven-five-special-conic-closure.json'),out=process.argv[2];
 fs.mkdirSync(out,{recursive:true});for(const f of F){const p=cover(f,old.find(r=>r.idx===f.idx));fs.writeFileSync(path.join(out,'ConicParameterRoots'+String(f.idx).padStart(4,'0')+'.lean'),emit(f.idx,p));}
}
