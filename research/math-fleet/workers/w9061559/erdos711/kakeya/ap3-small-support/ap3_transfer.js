"use strict";
// Requires the companion ap3_support.js. This second transfer tracks
// positive two-parameter configurations as well as concrete point sets.
const {
  assert, plus, minus, times, quotient, gcd, cumulative, classify, positiveDifferences
} = require("./ap3_support.js");

function normalize(points) {
  const sorted=points.slice().sort((a,b)=>a-b);
  if (sorted.some((p,i)=>i>0 && p===sorted[i-1])) return null;
  const shifted=sorted.map(p=>minus(p,sorted[0])), divisor=shifted.reduce(gcd,0);
  return shifted.map(p=>quotient(p,divisor));
}
const familyKey=points=>points.map(p=>p.join(",")).join(";");
function normalizeFamily(points) {
  const minima=[0,1].map(j=>Math.min(...points.map(p=>p[j])));
  const shifted=points.map(p=>p.map((x,j)=>minus(x,minima[j])));
  const divisors=[0,1].map(j=>shifted.map(p=>p[j]).reduce(gcd,0));
  assert(divisors.every(d=>d!==0), "expected a two-parameter shape");
  const scaled=shifted.map(p=>p.map((x,j)=>quotient(x,divisors[j])));
  const sort=rows=>rows.sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
  const forward=sort(scaled), reverse=sort(scaled.map(([a,b])=>[b,a]));
  return familyKey(forward)<familyKey(reverse) ? forward : reverse;
}
function doubledExtras(points) {
  const forms=new Map();
  for (const p of points) for (const q of points) if (p!==q) {
    const middle=p.map((x,i)=>plus(x,q[i]));
    const end=p.map((x,i)=>minus(times(4,x),times(2,q[i])));
    forms.set(middle.join(","),middle);
    forms.set(end.join(","),end);
  }
  return [...forms.values()];
}
function parameterWalls(points) {
  const walls=new Map();
  // Here point order can vary with the parameter. Include all three choices
  // of midpoint for each unordered triple of distinct sites.
  for (let i=0;i<points.length;++i) for (let j=i+1;j<points.length;++j)
    for (let k=0;k<points.length;++k) if (k!==i && k!==j) {
      const h=points[k].map((x,t)=>minus(minus(times(2,x),points[i][t]),points[j][t]));
      if (h[0]===0 || h[1]===0 || Math.sign(h[0])===Math.sign(h[1])) continue;
      const d=gcd(h[0],h[1]);
      const ratio=[quotient(Math.abs(h[1]),d),quotient(Math.abs(h[0]),d)];
      walls.set(ratio.join(","),ratio);
    }
  return [...walls.values()];
}
function extend(input, target) {
  const scalar=new Map(), families=new Map();
  const stats={scalarParents:input.scalar.length, parameters:input.families.length,
    scalarCases:0,specialCases:0,genericCases:0,specialQualified:0,genericQualified:0,max:0};
  function checkScalar(points, exceptional) {
    const a=normalize(points);
    if (a===null) return;
    const score=positiveDifferences(a).length;
    stats.max=Math.max(stats.max,score);
    if (score>=target) {
      scalar.set(a.join(","),a);
      if (exceptional) ++stats.specialQualified;
    }
  }
  for (const old of input.scalar) {
    const points=old.map(x=>times(2,x)), present=new Set(points), extra=new Set();
    for (const x of old) for (const y of old) if (x!==y) {
      extra.add(plus(x,y));
      extra.add(minus(times(4,x),times(2,y)));
    }
    for (const z of extra) if (!present.has(z)) {
      ++stats.scalarCases;
      checkScalar([...points,z],false);
    }
  }
  for (const old of input.families) {
    const doubled=old.map(p=>p.map(x=>times(2,x)));
    const present=new Set(doubled.map(p=>p.join(",")));
    for (const z of doubledExtras(old)) {
      if (present.has(z.join(","))) continue;
      const next=[...doubled,z];
      const evaluate=(u,v)=>next.map(([a,b])=>plus(times(u,a),times(v,b)));
      for (const [u,v] of parameterWalls(next)) {
        ++stats.specialCases;
        checkScalar(evaluate(u,v),true);
      }
      const M=Math.max(...next.flat().map(Math.abs));
      const representative=normalize(evaluate(1,plus(1,times(16,M))));
      ++stats.genericCases;
      if (representative===null) continue;
      const score=positiveDifferences(representative).length;
      stats.max=Math.max(stats.max,score);
      if (score>=target) {
        const f=normalizeFamily(next);
        families.set(familyKey(f),f);
        ++stats.genericQualified;
      }
    }
  }
  return {scalar:[...scalar.values()],families:[...families.values()],stats};
}
function startingFamilies() {
  const eight=classify(8,6);
  const result={scalar:[],families:[]};
  for (const shape of eight.saved) {
    if (shape.rays.length===1) result.scalar.push(cumulative(shape.rays[0]));
    else {
      assert(shape.rays.length===2 && shape.rank===5,"unexpected high-score dimension");
      const [a,b]=shape.rays.map(cumulative);
      result.families.push(a.map((x,i)=>[x,b[i]]));
    }
  }
  return result;
}
function summarize(stage) {
  return {...stage.stats, distinctScalarShapes:stage.scalar.length,
    distinctParameterFamilies:stage.families.length};
}
function runTransfer() {
  const eight=startingFamilies(),nine=extend(eight,9);
  const ten=extend(nine,12), eleven=extend(ten,16);
  const witness=[0,10,16,20,21,22,24,27,32,44,64];
  const obstructionSites=[112,120,126,128,129,130,132,135,140,144];
  const obstructionRows=[[1,128],[2,126],[3,126],[5,130],[6,120],[8,112],
    [9,126],[10,120],[12,120],[14,112],[16,112]];
  const occupied=new Set(obstructionSites);
  assert(occupied.size<obstructionRows.length &&
    new Set(obstructionRows.map(([d])=>d)).size===obstructionRows.length &&
    obstructionRows.every(([d,start])=>start%d===0 &&
      [start,plus(start,d),plus(start,times(2,d))].every(x=>occupied.has(x))),
    "invalid eleven-row obstruction");
  return {nine:summarize(nine),ten:summarize(ten),eleven:summarize(eleven),
    obstructionSites,obstructionRows,
    elevenMaximum:15,witness,steps:positiveDifferences(witness)};
}
module.exports={extend,startingFamilies,summarize,runTransfer};
if (require.main===module) process.stdout.write(JSON.stringify(runTransfer(),null,2)+"\n");
