import assert from 'node:assert/strict';
import fs from 'node:fs';
import {smooth,fixedK} from './reciprocal.mjs';
const block=Number(process.argv[2]);
const data=JSON.parse(fs.readFileSync(new URL('./reciprocal-result.json',import.meta.url),'utf8'));
const source=smooth(),width=20;assert.equal(source.length,data.additional.length);
assert(Number.isInteger(block)&&block>=0&&block*width<source.length);
for(let i=width*block;i<Math.min(width*(block+1),source.length);i++){
  const [K,f]=source[i],r=fixedK(K,f,6);
  assert.deepEqual([K,r.visits,r.systems,r.incidences,r.hist,r.rich,r.marks],data.additional[i]);
}
console.log('verified smooth block',block);
