'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const {check}=require('./cyclotomic-pin-incidence.js'),{linear}=require('./high-star-exact.js');
const {fallback}=require('./high-star-fallback.js'),{grade}=require('./seven-prime-grade.js'),{real}=require('./seven-eisenstein-tails.js');
const read=f=>JSON.parse(fs.readFileSync(f)),plain=x=>JSON.parse(JSON.stringify(x));
function verify(full){
 const models=read('../center-four-rim/low-angular-models.json'),fixed=read('fixed-bank-initial.json'),original=read('marked-chart-orbits.json');
 const shallow=read('cyclotomic-pin-incidence.json'),summ=read('high-stars-inventory.json'),extra=read('high-star-fallback.json'),data=read('seven-eisenstein-tails.json');
 const selected=original.filter(o=>o.outcome==='graded'&&o.colors===7);
 assert.equal(selected.length,79);assert.equal(summ.length,79);assert.equal(shallow.length,10);
 assert.equal(original.reduce((s,x)=>s+x.images.length,0),250);
 assert.deepEqual(summ.map(r=>[r.model,r.chart]),selected.map(r=>[r.model,r.chart]));
 assert.deepEqual(shallow.map(s=>s.grades.three.maximum),[14,11,14,12,14,13,13,13,13,13]);
 if(full){assert.deepEqual(plain(check(models,fixed)),shallow);assert.deepEqual(plain(fallback(models,fixed,summ)),extra);}
 const rows=[],tails=[],seen=new Set();
 for(const m of [0,1,2,3,4,5,7]){
  const proj=read('high-stars-'+m+'.json'),grades=read('seven-prime-model-'+m+'.json');
  assert.deepEqual(proj.map(t=>t.chart),selected.filter(s=>s.model===m).map(s=>s.chart));
  assert.deepEqual(grades.map(t=>t.chart),proj.map(t=>t.chart));
  for(let j=0;j<proj.length;j++){
   const b=proj[j],r=grades[j],sm=summ.find(s=>s.model===m&&s.chart===b.chart);
   assert.equal(b.counts.checked,2999);assert.equal(b.counts.impossible+b.counts.linearOrQuadratic+b.counts.generic,2999);
   assert.equal(b.isolatedByHighStars,sm.cut);assert.equal(b.generic.length,b.counts.generic);
   if(full)assert.deepEqual(plain(linear(models[m],b.chart,m)),b);
   const p=b.isolatedByHighStars?b:extra.charts.find(v=>v.model===m&&v.chart===b.chart);
   assert(p&&(p.isolatedByHighStars||p.identicallyFifthRim));
   if(full)assert.deepEqual(plain(grade(models[m],p)),r);
   if(r.wholeMarkedSetDegenerate){assert.equal(r.rows.length,0);rows.push([m,b.chart,0,0]);continue;}
   const ids=r.rows.flatMap(q=>q.indices).sort((a,b)=>a-b);
   assert.deepEqual(ids,Array.from({length:r.listedCarriers},(_,i)=>i));
   const components=new Map();
   for(const row of r.rows)for(const t of row.components){
    const k=JSON.stringify(t.coefficients);if(components.has(k))assert.deepEqual(components.get(k),t);else components.set(k,t);
    assert(t.upper!==null);assert.equal(t.roots.length,t.coefficients.length-1);assert.equal(new Set(t.roots.map(r=>r.root)).size,t.roots.length);
    assert.equal(Math.max(...t.roots.map(r=>r.upper)),t.upper);
   }
   assert.equal(components.size,r.gradedComponents);
   const here=[...components.values()].filter(t=>t.upper>=17);assert.equal(here.length,r.unresolved);
   for(const t of here){
    const k=[m,b.chart,JSON.stringify(t.coefficients)].join('|');assert(!seen.has(k));seen.add(k);
    const a=data.find(s=>s.model===m&&s.chart===b.chart&&JSON.stringify(s.coefficients)===JSON.stringify(t.coefficients));
    assert(a&&a.upper<17);const actual=real(m,b.chart,t.coefficients);assert.deepEqual(plain(actual),a);tails.push(a);
   }
   rows.push([m,b.chart,r.gradedComponents,r.unresolved]);
  }
 }
 assert.deepEqual(rows,read('seven-prime-summary.json'));assert.equal(tails.length,data.length);assert.equal(data.length,39);
 const total=rows.reduce((a,b)=>a+b[2],0);assert.equal(total,3022);
 return {charts:rows.length,highOnly:summ.filter(s=>s.cut).length,extraMarked:extra.charts.length,
  components:total,modularExceptions:tails.length,terminalPhysicalUpper:Math.max(...tails.map(t=>t.upper)),unresolved:0,full};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--full'))));
