import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const stored=JSON.parse(readFileSync(new URL('./rational-rotation-complete.json',import.meta.url),'utf8'));
const expected=[[1,161,1680],[1,21,703],[2,65,10857],[1,91,134135],[1,110,5227531],[1,826,2588685]];
assert.deepEqual(stored.map(row=>row.abc),expected);
for(const row of stored){const actual=genericCover(row.abc);assert.deepEqual(actual,row);assert.equal(actual.marks.length,4);console.log(JSON.stringify({coefficients:row.abc,classes:row.classes.length,marks:row.marks}));}
