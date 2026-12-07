import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {omitFromProgression} from './omit-from-progression.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const rows=read('census.json').levels[39], checked=read('omission-crosscheck.json');
let nodes=0,words=0;
for(const [i,row] of rows.entries()){
  const r=omitFromProgression(BigInt(row.seed),39);
  assert.deepEqual(r.solutions,row.answers);
  assert.deepEqual({seed:row.seed,nodes:r.nodes,answers:r.solutions.length},checked.seeds[i]);
  nodes+=r.nodes;words+=r.solutions.length;
}
assert.equal(nodes,4430594);assert.equal(words,337);
console.log(JSON.stringify({nodes,words}));
