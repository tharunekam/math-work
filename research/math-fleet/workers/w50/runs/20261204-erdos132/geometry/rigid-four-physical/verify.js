'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),{shallow}=require('./shallow.js'),{support}=require('./full-support.js');
const {grade}=require('../rigid-three-physical/seven-prime-grade.js'),{catalogue}=require('./marked-orbits.js');
const read=f=>JSON.parse(fs.readFileSync(f)),plain=x=>JSON.parse(JSON.stringify(x));
function check(which,flag){
 const M=read('../center-four-rim/rigid-four-models.json'),sh=read('shallow.json'),orbits=read('marked-orbits.json'),summary=read('isolated-summary.json');
 assert.equal(M.length,11);assert.equal(orbits.reduce((s,o)=>s+o.images.length,0),330);
 assert.equal(orbits.length,117);const active=orbits.filter(z=>z.colors===8&&z.outcome==='graded');
 assert.equal(active.length,111);assert.deepEqual(active.map(z=>[z.model,z.chart]),summary.map(r=>r.slice(0,2)));
 if(which==='shallow'){const m=Number(flag);assert.deepEqual(plain(shallow(m,M[m])),sh[m]);return {shallow:m};}
 if(which==='orbits'){assert.deepEqual(catalogue(M),orbits);return {orbits:orbits.length};}
 const result=[];for(const m of [...new Set(active.map(x=>x.model))]){
  const rows=read('model-'+m+'.json');assert.deepEqual(rows.map(r=>r[0].chart),active.filter(x=>x.model===m).map(x=>x.chart));
  for(const [q,z] of rows){
   assert(q.model===m&&q.totalWords===512&&q.quadratics&&q.genericWords.length<11);assert(z.model===m&&z.chart===q.chart&&!z.unresolved);
   for(const t of z.rows)for(const v of t.components){assert(v.upper!==null&&v.upper<17&&v.roots.length===v.coefficients.length-1);assert.equal(Math.max(...v.roots.map(x=>x.upper)),v.upper);}
   if(which==='all'||(String(m)===which&&q.chart===flag)){
    assert.deepEqual(plain(support(m,M[m],q.chart,sh[m].result.grades.three.maximum)),q);assert.deepEqual(plain(grade(M[m],q)),z);
   }
   result.push([m,q.chart,q.genericWords.length,q.quadratics.length,z.gradedComponents||0,z.unresolved]);
  }
 }assert.deepEqual(result,summary);return {models:11,charts:111,carriers:summary.reduce((n,r)=>n+r[3],0),components:summary.reduce((n,r)=>n+r[4],0),unresolved:0};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check(process.argv[2],process.argv[3])));
