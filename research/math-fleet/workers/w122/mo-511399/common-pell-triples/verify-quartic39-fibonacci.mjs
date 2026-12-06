import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { genericCover } from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import { obstructionFor } from './compact-pell-obstructions.mjs';

const receipts=JSON.parse(readFileSync(new URL('./quartic39-fibonacci-fibers.json',import.meta.url),'utf8'));
for(const expected of receipts){
  const quartic=expected.abc[1]===1523;
  const result=genericCover(expected.abc,quartic?row=>obstructionFor(39,row):undefined);
  assert.deepEqual(result,expected);
  console.log(result.abc,result.marks);
}
