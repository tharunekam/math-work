import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const all=JSON.parse(readFileSync(new URL('full-fibers.json',import.meta.url),'utf8'));
let classes=0,inputs=0;
for (const record of all) {
  assert.deepEqual(genericCover(record.abc),record);
  classes+=record.classes.length;
  for (const [i,j] of record.marks) {
    const x=BigInt(i),y=BigInt(j);
    assert(record.abc.reduce((z,a)=>z*(1n+BigInt(a)*x),1n)===y*y);
    inputs++;
  }
}
assert.deepEqual([all.length,classes,inputs],[6,68,22]);
console.log(JSON.stringify({curves:all.length,classes,inputs}));
