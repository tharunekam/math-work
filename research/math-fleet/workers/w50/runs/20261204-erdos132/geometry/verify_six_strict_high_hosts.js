'use strict';
const {sixSmallHosts,projectedSixHigh}=require('./verify_six_circular_high_hosts.js');
const ordinary=require('./six-circular-angular-sections.json'),strict=require('./six-circular-smaller-palettes.json');
const preceding=require('./six-circular-high-finite.json'),expected=require('./six-strict-seven-regular-receipt.json');
const key=r=>r.N+'|'+r.pins.join(',');
function chords(r){const v=new Set();for(const i of r.pins)for(const j of r.pins)if(i!==j)v.add(Math.min(Math.abs(i-j),r.N-Math.abs(i-j)));return v.size}
const known=new Set(preceding.map(key)),seen=new Map();
for(const r of sixSmallHosts(ordinary.charts).filter(r=>chords(r)>=7))if(!known.has(key(r)))throw Error('ordinary grade coverage gap');
const summary={};
for(const [q,c] of Object.entries(strict)){
 const finite=sixSmallHosts(c.charts),high=finite.filter(r=>chords(r)>=7),extra=high.filter(r=>!known.has(key(r)));
 for(const r of extra)seen.set(key(r),r);
 summary[q]={finite:finite.length,high:high.length,extra:extra.length};
}
const added=[...seen.values()].map(r=>projectedSixHigh(r.N,r.pins,chords(r)));
if(JSON.stringify(added)!==JSON.stringify(expected))throw Error('changed new finite host receipt');
const all=[...preceding,...added],grades=all.flatMap(r=>r.grades);
if(known.size!==190||all.length!==197||grades.length!==872||grades.some(g=>g.maximum>1))throw Error('incomplete finite census');
console.log(JSON.stringify({summary,finiteHosts:all.length,primitiveUnitGrades:grades.length,maximum:Math.max(...grades.map(g=>g.maximum))}));
