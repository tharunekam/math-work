import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {modulesFromProof} from './partition.mjs';
import {emitIntegral} from './emit.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const result=emitIntegral(read('../../crossing-residuals21.tsv'),JSON.parse(read('lower29.json')));
for(const [name,source] of Object.entries(modulesFromProof(result.lean,29)))assert.equal(source,read(name));
assert.deepEqual(result.checked,JSON.parse(read('conditioned29.json')));
console.log(JSON.stringify({leaves:result.checked.length,least_excess:Math.min(...result.checked.map(r=>r.excess)),lower:29}));
