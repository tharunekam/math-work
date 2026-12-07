import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {certify} from './cubic-covers.mjs';
const expected=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
const records=certify();
assert.deepEqual(records,expected);
console.log(JSON.stringify({cubicCovers:records.length,rankBounds:records.map(r=>[r.main.rank.rank,r.twist.rank.rank]),gusicRows:6*2*3}));
