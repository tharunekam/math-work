import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {symbolicStrip} from './binary-strip.mjs';
import {screen} from './five-suffix-screen.mjs';

const read=async name=>JSON.parse(await readFile(new URL(name,import.meta.url),'utf8'));
const thresholds=await read('minimal-gap-thresholds.json');
const record=await read('five-white-one-pass.json');
let tails=thresholds.four.flatMap(([,a,b,c,d])=>
  Array.from({length:d},(_,j)=>[j,a,b,c]));
assert.equal(tails.length,record.orientations);
for(const expected of record.stages) {
  const result=screen(expected.width,tails,record.threshold-1,symbolicStrip);
  assert.deepEqual(result.stats,expected);
  tails=result.unresolved.map(gaps=>gaps.slice(1));
}
assert.equal(tails.length,0);
let value=record.threshold-1;
for(const bound of record.period_bounds_from_five) {
  assert.equal(value,bound);
  value+=7*(Math.floor(value/4)+1)+2;
}
console.log(JSON.stringify({threshold:record.threshold,remaining:tails.length,
  periods:record.period_bounds_from_five}));
