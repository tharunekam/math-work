import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {symbolicStrip} from './binary-strip.mjs';
import {follow,recurrentGraph} from './five-cycle-range.mjs';
import {cyclicGraph} from './cyclic-strip-classes.mjs';
const record=JSON.parse(await readFile(new URL('./cyclic-strip-census.json',import.meta.url),'utf8'));
let candidates=[];
for(let period=2;period<=23;period++) {
  for(let gap=0;2*gap<=period-2;gap++) candidates.push([period-2-gap,gap]);
}
for(const stage of record.stages) {
  if(stage.width>=18)candidates=candidates.filter(([a,b])=>a+b+2>=17);
  assert.deepEqual(candidates,stage.entries.map(e=>e.g));
  const diagram=symbolicStrip(stage.width), open=[];
  for(const entry of stage.entries) {
    const result=cyclicGraph(stage.width,entry.g,diagram);
    assert.equal(result.vertices,entry.v);
    assert.deepEqual(result.components.map(c=>[c.size,c.period,c.mixed]),entry.cycles);
    if(result.ambiguous)open.push(entry.g);
  }
  candidates=open;
}
for(const result of [...record.sharp_targets,...record.four_white_period_81,...record.period23_larger_widths]) {
  assert.deepEqual(cyclicGraph(result.width,result.gaps,symbolicStrip(result.width)),result);
}
const triple=record.tripled_period_18;
assert.deepEqual(recurrentGraph(16,triple.gaps,symbolicStrip(16)),triple);
let rows=Array.from({length:65536},(_,i)=>i);
const word=[12,4].flatMap(n=>[0,...Array(n).fill(1)]);
for(const size of record.tripled_period_18_warm_sizes) {
  assert.equal(rows.length,size);
  for(const color of word)rows=follow(rows,color,16);
}
assert.equal(rows.length,record.tripled_period_18_warm_sizes.at(-1));
console.log(JSON.stringify(record.counts));
