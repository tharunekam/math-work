import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {verifiedInputs, recount, bound} from './check-seven-progression-bounds.mjs';

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const products = read('seven-products-26.json');
const seen = new Set();
for (const row of products) {
  const context = verifiedInputs.get(row.T);
  assert(context && !seen.has(row.T));
  seen.add(row.T);
  assert.equal(context.lastMultiplier,2**22);
  assert.equal(context.lastQuota,row.previous_quota);
  assert.equal(row.multiplier,2**26);
  const q = recount(row,context.explicit,context.R,context.m,context.a,context.k);
  assert.equal(q,row.final_quota);
}
const expected = read('seven-unbounded-four.json');
const proved = expected.map(record => bound(record.maximum7,record.maximum3));
assert.deepEqual(proved,expected);
assert(proved.slice(0,4).every(row => row.numerators.every(x => BigInt(x)>0n)));
assert(proved.slice(4).every(row => BigInt(row.numerators[1])>0n));
console.log('Higher-cutoff mixed conductors',JSON.stringify(proved));
