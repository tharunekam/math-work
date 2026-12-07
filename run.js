'use strict';
const assert=require('node:assert/strict'),s=require('./receipt.json'),sys=require('./port/run').original(),opt={grids:s.grids,local:s.local,taylor:s.taylor},parts=sys.ingredients(s.L,opt),M=sys.model(s.L,parts);
assert.equal(s.order,46);assert.equal(s.L,42);assert.equal(s.goalTrillionths,'1193503045604');assert.equal(s.range[0],0);assert.equal(s.range[1],711643);assert.equal(parts.taylor.length,1);assert.equal(parts.taylor[0].rows.length,23);
const pop=require('./port/energy-dag')(s.order,s.L,[]).count;assert.equal(String(pop),s.population);
const rows=M.entries.map(e=>sys.record(M,e.row));let at=0;for(const x of rows){assert.equal(x[0],at);assert(x[1]>at);at=x[1];assert(x[4]&&BigInt(x[2])*100000n>BigInt(s.goalTrillionths));}assert.equal(at,711643);assert.equal(rows.length,17);assert.deepEqual(rows.map(x=>x[2]),s.prices);
console.log(JSON.stringify({n:46,L:42,population:String(pop),maximumVariance:at,coarse:rows.length,minimum:Math.min(...s.prices),strict:true}));
