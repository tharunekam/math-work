import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const stored=JSON.parse(readFileSync(new URL('./resonant-first-complete.json',import.meta.url),'utf8'));
const actual=genericCover([40,71,28922671]);
assert.deepEqual(actual,stored);
assert.deepEqual(actual.marks.map(row=>row[0]),['9','2544','10184','16646440800']);
console.log(JSON.stringify(actual,null,2));
