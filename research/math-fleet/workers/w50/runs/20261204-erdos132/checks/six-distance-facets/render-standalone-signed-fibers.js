'use strict';
function emit(core,C,ranges,original,models){
 const id=String(C.idx).padStart(4,'0'),ns='Erdos132.ConicSignReplay.F'+id,quad=a=>{
  if(a.length>3)throw Error('nonquadratic input');return '⟨'+[0,1,2].map(i=>a[i]||'0').join(',')+'⟩';};
 const source=[core,'','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace '+ns,'open Erdos132.ConicSignReplay','',
  'def diagram : Family := ⟨'+quad(C.Q)+',['+C.P.map(([x,y])=>'('+quad(x)+','+quad(y)+')').join(',')+']⟩',''];let seen=0;
 for(const [fi,p] of ranges.entries())for(const [ci,b] of p.cells.entries())if(b.root>=0){
  const oi=original.roots.findIndex(v=>v.root===b.root&&v.factor.join()===p.factor.join()),
   m=models.findIndex(v=>v.family==='conic'&&v.idx===C.idx&&v.ordinal===oi);
  if(m<0||oi<0||JSON.stringify(models[m].xy)!==JSON.stringify(original.roots[oi].xy))throw Error('missing original coordinate correspondence');
  const k='cell'+String(m).padStart(4,'0');source.push('def '+k+' : Cell :=',
   '  ⟨'+[m,fi,ci,p.den,b.lo,b.hi,'['+models[m].xy.map(pt=>'('+pt.join(',')+')').join(',')+']'].join(',')+'⟩',
   'theorem '+k+'_six_bounds_per_pin : measures diagram '+k+'=true := by decide',
   '#print axioms '+ns+'.'+k+'_six_bounds_per_pin','');seen++;
 }
 if(seen!==original.roots.length)throw Error('incomplete family');source.push('end '+ns,'');return source.join('\n');
}
module.exports=emit;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  core=fs.readFileSync(path.join(__dirname,'ConicSignReplayCore.lean'),'utf8'),C=read('seven-five-conic-stars.json'),G=read('seven-five-generic-conic-closure.json'),
  SP=read('seven-five-special-conic-closure.json'),M=read('seven-physical-observer-inputs.json'),cover=require('./certify-all-real-conic-parameters.js'),out=process.argv[2];
 if(!out)throw Error('output directory required');fs.mkdirSync(out,{recursive:true});for(const f of G){
  const c=C.find(z=>z.idx===f.idx),sp=SP.find(z=>z.idx===f.idx),num=String(f.idx).padStart(4,'0');
  fs.writeFileSync(path.join(out,'ConicSignedReplay'+num+'.lean'),emit(core,c,cover(f,sp),sp,M));}
}
