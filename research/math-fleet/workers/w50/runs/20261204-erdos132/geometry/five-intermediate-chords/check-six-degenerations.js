'use strict';
const assert=require('node:assert/strict'),cover=require('./cover-6.json');
const {sixRecordBank,sixPencilResidues}=require('./six-observer-pencils.js'),{sixResidueGrade}=require('./six-residue-grade.js'),{twoParameterSix}=require('./two-parameter-six.js');
const {jointSix}=require('../verify_six_joint_coordinates.js'),{genericPaletteFibers}=require('./generic-palette-fibers.js'),{criticalRationalCharts}=require('./critical-rational-charts.js');
const mode=process.argv[2],i=Number(process.argv[3]),swap=Number(process.argv[4])||0;
if(mode==='rank'){
 const B=sixRecordBank(cover.terminal[i],!!swap),rows=[];
 assert.deepEqual(twoParameterSix(cover.terminal[i]),require('./six-two-parameter-generic.json')[i]);
 for(let j=0;j<B.records.length;j+=240){const shard=sixPencilResidues(B,j,240);assert.deepEqual(shard,require('./six-curves-'+i+'-'+swap+'/'+j+'.json'));rows.push(...shard.result);}
 const v=sixResidueGrade(B,rows);assert.deepEqual(v,require('./six-curves-'+i+'-'+swap+'/grade.json'));assert.equal(v.open.length,0);console.log(i,swap,v.qualified,'eligible factors, zero surviving');
}else if(mode==='sharp'){
 if(i===15){const g=genericPaletteFibers(require('./six-continuous/15-generic.json'));assert.deepEqual(g,require('./six-continuous/15-generic-grade.json'));assert.equal(g.critical.length,0);}
 if(i===4||i===17){const host=cover.terminal[i],m=Math.min(...host.P.map(q=>q[0])),chart={h:host.h,classes:6,sites:host.P.map(([a,j])=>[a-m,j])};
  const v={i,chart,...jointSix(chart,5,3,true,true)};assert.deepEqual(v,require('./six-continuous/'+i+'-critical.json'));const g=criticalRationalCharts(v);assert.deepEqual(g,require('./six-continuous/'+i+'-physical.json'));assert.ok(g.maximum<17);console.log(i,g.cases,g.maximum);}
}else throw Error('unknown grade');
