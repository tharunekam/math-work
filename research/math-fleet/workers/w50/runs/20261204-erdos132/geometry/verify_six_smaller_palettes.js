'use strict';
const assert=require('node:assert/strict');
const {circularGapCensus,normalizedCircleCharts}=require('./verify_seven_angular_charts.js');
const saved=require('./six-circular-smaller-palettes.json');
for(const q of [3,4,5,6,7]){
 const all=[];for(let r=1;r<=6;r++)all.push(...circularGapCensus(6,r,q).term);
 const result={n:all.length,charts:normalizedCircleCharts(all.filter(a=>a.rays.length<=2),6,0),higher:all.filter(a=>a.rays.length>2)};
 assert.deepEqual(result,saved[q]);console.log(JSON.stringify({q,terminal:all.length,isolated:result.charts.discrete.length,oneParameter:result.charts.continuous.length,higher:result.higher.length}));
}
