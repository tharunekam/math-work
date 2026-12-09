'use strict';
const {grade}=require('./quadratic-pin-incidence.js');
const {field}=require('./cyclotomic-pin-incidence.js');
const {linear}=require('./high-star-exact.js');
function fallback(models,fixed,inventory){
 const result=[],banks=[];
 for(const m of [0,2]){
  const M=models[m],K=field(M.torsion);
  const raw=grade(m,M.pins.map(x=>x[1]),fixed[m],K,true,true);
  const cap=raw.grades.three.maximum;banks.push(raw);
  for(const row of inventory.filter(r=>r.model===m&&!r.cut)){
   if(row.chart==='circle-0-0'){result.push({model:m,chart:row.chart,identicallyFifthRim:true});continue;}
   const d=linear(M,row.chart,m,{shallowBound:cap,paletteConstants:raw.paletteConstants});
   if(!d.isolatedByHighStars)throw Error('open high star chart '+m+' '+row.chart);
   result.push(d);
  }
 }
 return {banks,charts:result};
}
module.exports={fallback};
if(require.main===module){const fs=require('node:fs'),read=f=>JSON.parse(fs.readFileSync(f));
 console.log(JSON.stringify(fallback(read('../center-four-rim/low-angular-models.json'),read('fixed-bank-initial.json'),read('high-stars-inventory.json'))));}
