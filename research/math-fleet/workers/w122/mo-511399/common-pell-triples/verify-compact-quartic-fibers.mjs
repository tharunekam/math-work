import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { genericCover } from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import { obstructionFor } from './compact-pell-obstructions.mjs';

const receipt=JSON.parse(readFileSync(new URL('./compact-quartic-fibers.json',import.meta.url),'utf8'));
for(const row of receipt){
  const t=BigInt(row.t),B=t*t+2n,C=B**4n-4n*B**3n+5n*B*B-3n*B+1n;
  assert(BigInt(Number(C))===C);
  const result=genericCover([1,Number(B),Number(C)],candidate=>obstructionFor(row.t,candidate));
  assert.deepEqual(result,row.result);
  const guaranteed=[B-1n,(t*t-t+1n)**2n-1n,(t*t+t+1n)**2n-1n,(t**3n+t)**2n-2n];
  assert.deepEqual(result.marks.map(([x])=>BigInt(x)),guaranteed);
  console.log('Complete quartic fiber',row.t,result.marks.map(([x])=>x).join(', '));
}
