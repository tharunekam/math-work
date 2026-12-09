'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const read=f=>JSON.parse(fs.readFileSync(f)),plain=x=>JSON.parse(JSON.stringify(x));
const {linear}=require('./high-star-exact.js'),{grade}=require('./seven-prime-grade.js');
const {field}=require('./cyclotomic-pin-incidence.js'),{grade:fixedGrade}=require('./quadratic-pin-incidence.js');
function run(m,name){
 const models=read('../center-four-rim/low-angular-models.json'),M=models[m];
 if(name==='shallow'){
  const args=read('fixed-bank-initial.json')[m],r=fixedGrade(m,M.pins.map(a=>a[1]),args,field(M.torsion));
  assert.deepEqual(plain(r),read('cyclotomic-pin-incidence.json')[m]);return 'shallow '+m;
 }
 const ordinary=read('high-stars-'+m+'.json').find(z=>z.chart===name),saved=read('seven-prime-model-'+m+'.json').find(z=>z.chart===name);
 assert.deepEqual(plain(linear(M,name,m)),ordinary);
 let packet=ordinary;
 if(!ordinary.isolatedByHighStars){
  const f=read('high-star-fallback.json'),actual=f.charts.find(z=>z.model===m&&z.chart===name);
  if(!actual.identicallyFifthRim){
   const bank=fixedGrade(m,M.pins.map(a=>a[1]),read('fixed-bank-initial.json')[m],field(M.torsion),true,true);
   assert.deepEqual(plain(bank),f.banks.find(z=>z.model===m));
   assert.deepEqual(plain(linear(M,name,m,{shallowBound:bank.grades.three.maximum,paletteConstants:bank.paletteConstants})),actual);
  }packet=actual;
 }
 assert.deepEqual(plain(grade(M,packet)),saved);return 'marker '+m+' '+name+' '+(saved.gradedComponents||0)+' '+saved.unresolved;
}
module.exports={run};
if(require.main===module)console.log(run(Number(process.argv[2]),process.argv[3]));
