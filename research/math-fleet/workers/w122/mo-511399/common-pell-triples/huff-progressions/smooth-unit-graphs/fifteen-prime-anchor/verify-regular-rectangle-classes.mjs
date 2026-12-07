import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {regularClasses,checkDirect} from './regular-rectangle-arithmetic.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const model=read('degenerate-supported-rectangles.json'), classes=read('degenerate-rectangle-orbits.json').classes;
const expected=read('regular-rectangle-classes.json'), lookup=new Map(expected);
const rows=model.smoothRows.rectangles;
const stats={rectangles:0,positive:0,progressions:0,states:0,impossible:0,beyondCutoff:0};
let positiveSeeds=0,emptySeeds=0,peak=0;
for (const [i,row] of rows.entries()) {
  if (!classes[i].length) {assert(!lookup.has(i));continue;}
  const record=regularClasses(row,classes[i]);
  assert.deepEqual(record,lookup.get(i));
  checkDirect(row,classes[i],record);
  stats.rectangles++;
  if (record.some(v=>v.residues.length)) {
    stats.positive++;
    if (!model.bounded[i].coeff.length) stats.beyondCutoff++;
  } else stats.impossible++;
  for (const entry of record) {
    if (entry.residues.length) positiveSeeds++; else emptySeeds++;
    stats.progressions+=entry.residues.length;stats.states+=entry.work;
    for (const [,period] of entry.local) peak=Math.max(peak,period);
  }
}
assert.equal(lookup.size,stats.rectangles);
assert.deepEqual(stats,{rectangles:1435,positive:705,progressions:2942,states:170986,impossible:730,beyondCutoff:215});
assert.deepEqual([positiveSeeds,emptySeeds,peak],[741,870,56483]);
const fiber=read('square-coefficient-8-35-770883.json');
assert.deepEqual(genericCover([8,35,770883]),fiber);
console.log(JSON.stringify({stats,positiveSeeds,emptySeeds,peak,fiber:fiber.marks},null,2));
