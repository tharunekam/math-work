import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {evenFibres,oddCliques} from './parity.mjs';
const src=JSON.parse(readFileSync(new URL('census.json',import.meta.url),'utf8'));
const all=oddCliques(evenFibres(src.initial_masks),40);
assert.deepEqual(all.map(r=>r.answers),src.levels[40].map(r=>r.answers));
assert.equal(all.reduce((n,r)=>n+r.even_words,0),35373);
assert.equal(all.reduce((n,r)=>n+r.nodes,0),183698748);
console.log(JSON.stringify(all,null,2));
