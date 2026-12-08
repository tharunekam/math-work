'use strict';
const assert=require('node:assert/strict');
const {triangleSeedOrbits}=require('./two_triangle_seed_orbits.js'),{integerPolynomials}=require('./verify_eight_seven_chords.js'),F=integerPolynomials(),orbits=triangleSeedOrbits();
let total=0,branches=0,exceptions=0;const finite=[];
for(const [i,o] of orbits.entries()){
 const v=require('./two-triangle-full-orbits/seed-'+i+'.json');assert.deepEqual(v.tag,o.tag);assert.equal(v.members,o.members);total+=v.members;
 for(const b of v.grades){assert.equal(b.generic<10,true);branches++;for(const z of b.unresolved){exceptions++;const f=z.f.split(',').map(BigInt);let a=[1n],c=[],order=0;
 for(let n=1;n<=12;n++){[a,c]=[F.sub(a,F.shift(c.map(x=>3n*x),1)),F.add(c,F.shift(a,1))];if(F.gcd(f,c).length===f.length){order=n;break;}}
 if(order){assert([4,9,12].includes(order));finite.push({seed:i,f:z.f,cyclicOrder:order});}else{assert.equal(i,14);assert.equal(z.f,'2,1');finite.push({seed:i,f:z.f,rational:-2});}}}}
assert.equal(total,600);assert.equal(orbits.length,26);console.log(JSON.stringify({total,orbits:orbits.length,branches,exceptions,finite}));
