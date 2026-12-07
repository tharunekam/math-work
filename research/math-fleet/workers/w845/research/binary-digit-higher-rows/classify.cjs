'use strict';
const assert=require('node:assert/strict');
const {solveFamily,verifyRows}=require('./character-families.cjs');
const {rawSet}=require('./raw-set.cjs');
const m=require('./character-families.json');
for(const [file,maximum,visits] of [...m.freeRows,...m.highRows]){
 const r=require('./'+file);
 assert.ok(r.exhausted&&r.horizon>maximum&&r.counts.length===maximum+2&&r.counts.at(-2)>0&&r.counts.at(-1)===0);
 assert.equal(r.maximum,maximum);assert.equal(r.visits,visits);verifyRows(r);
 if(process.argv.includes('--full')){const t=solveFamily(r.free,r.horizon);assert.deepEqual(t,r);assert.deepEqual(rawSet(r.free,r.horizon).counts,r.counts);}
}
console.log(JSON.stringify(m));
