'use strict';
const assert=require('node:assert/strict'),sc=require('./original/sector/run').original(),engine=require('./original/evaluate'),targets=require('./targets.json'),selected=process.argv.includes('--energy')?[Number(process.argv[process.argv.indexOf('--energy')+1])]:[44,46,48];
if(process.argv.includes('--full-inputs')){const v=require('./original/sector/corrected/input/run').inputs();assert.deepEqual(v.b.inputs(),v.p);}
for(const L of selected){
 const target=targets[L];assert.ok(target);
 const lo=1000-Math.ceil(42*(L/82)**.82),hi=1000+Math.ceil(18*(L/82)**.92);
 const grids=[[lo-2,hi+1],[lo,hi],[lo+1,hi],[lo+2,hi-1],[lo+4,hi-2],[lo+7,hi-3]];
 const spec={grids,local:[target.grid],taylor:[target.grid]},r=engine.run(sc,L,spec);
 assert.equal(r.n,46);assert.equal(r.L,L);assert.equal(r.end,711643);assert.equal(r.closed,true);
 assert.equal(r.minimum,target.minimum);assert.equal(r.missing,0);assert.equal(r.cells.length,17);
 let at=0;for(const [u,v,c,,pass]of r.cells){assert.equal(u,at);assert.ok(v>u&&pass);assert.ok(BigInt(c)*100000n>1193503045604n);at=v;}
 assert.equal(at,r.end);console.log(JSON.stringify(r));
}