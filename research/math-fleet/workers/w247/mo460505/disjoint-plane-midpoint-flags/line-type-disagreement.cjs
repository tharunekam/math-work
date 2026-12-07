'use strict';
const assert=require('node:assert/strict');
const {models,range}=require('./pasch-cone-fillings.cjs');
const m=models[0],deg=m.lines.map(l=>m.pasches.filter(f=>f.includes(l)).length);
for(const d of [1,3]) {
  const orbit=range(26).filter(i=>deg[i]===d);
  assert.equal(orbit.length,13);
  for(const p of range(13))assert.equal(orbit.filter(i=>m.lines[i].includes(p)).length,3);
  const reached=new Set([orbit[0]]);
  for(const i of reached)for(const j of orbit)if(m.lines[i].some(x=>m.lines[j].includes(x)))reached.add(j);
  assert.equal(reached.size,13);
}
const incidenceProfiles=models.map(model=>{
  const counts=model.lines.map(l=>model.lines.filter(q=>{
    if(l.some(p=>q.includes(p)))return false;
    const prod=l.flatMap(p=>q.map(r=>model.op[p][r]));
    const mult=[...new Set(prod)].map(t=>prod.filter(x=>x===t).length);
    return mult.includes(3)||mult.filter(x=>x===2).length===3;
  }).length);
  const atPoint=range(13).map(p=>counts.filter((u,id)=>u>=7 && model.lines[id].includes(p)).length);
  assert.ok(atPoint.every(k=>k>=3));
  return {numberOfHighLines:counts.filter(n=>n>=7).length,
    excessAtPoints:atPoint.reduce((a,k)=>a+k-3,0),atPoint};
});
assert.deepEqual(incidenceProfiles.map(p=>[p.numberOfHighLines,p.excessAtPoints]),[[13,0],[18,15]]);
const cases=[];
for(let a=1;a<=13;a+=2) {
  // Nine times the maximum of 2*a*w-9*w*w on -1 <= w <= 1.
  const phi9=a<=9?a*a:9*(2*a-9);
  assert.ok(171*a*a <= 189*phi9-18);
  cases.push({a,phiTimesNine:phi9,equality:171*a*a===189*phi9-18});
}
assert.deepEqual(cases.filter(x=>x.equality).map(x=>x.a),[1,13]);
for(let d=0;d<=66;d++)assert.equal(d*(d-1)-5*13*d+9*143,(d-33)**2+198);
const lines=2926,pure=29*lines/38,weak=lines-pure,activePoints=3*weak/27;
assert.equal(pure,2233);assert.equal(weak,693);assert.equal(activePoints,77);
assert.ok(2*(1+2*27)>activePoints);assert.notEqual(weak%13,0);
const endpoint=2455*lines/19;
assert.equal(endpoint,378070);assert.equal((endpoint-lines)%8,0);
console.log(JSON.stringify({cases,incidenceProfiles,unweightedMinimumLocalTypeDisagreements:lines,
  hypotheticalEquality:{pure,weak,activePoints,minimumPointsPerWeakSign:55},
  allCyclicSumSquareBound:endpoint-8,varianceUpperBound:[endpoint-8,4*lines]},null,2));