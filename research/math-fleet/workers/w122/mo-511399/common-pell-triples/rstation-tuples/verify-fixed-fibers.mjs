import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const expected=JSON.parse(readFileSync(new URL('./complete-fixed-fibers.json',import.meta.url),'utf8'));
for(const receipt of expected){
  const actual=genericCover(receipt.abc);
  assert.deepEqual(actual,receipt);
  console.log(JSON.stringify({abc:actual.abc,classes:actual.classes.length,marks:actual.marks}));
}
console.log(JSON.stringify({complete_fibers:expected.length,verdict:'passed'}));
