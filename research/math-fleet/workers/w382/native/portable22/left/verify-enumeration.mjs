import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {left22} from './enumerate.mjs';
const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const caps=read('../../../checker/forward-capacities-45.json').capacities;
const expected=read('physical.json');
const words=[],parts=[];let nodes=0;
for(let prefix=0;prefix<1024;prefix++){
  const row=left22(caps,prefix);
  for(const w of row.words)words.push(w);
  parts.push([row.nodes,row.words.length]);nodes+=row.nodes;
}
words.sort((a,b)=>a-b);
const bytes=Buffer.alloc(8*words.length);
words.forEach((w,i)=>bytes.writeBigUInt64LE(BigInt(w),8*i));
assert.equal(new Set(words).size,words.length);
assert.deepEqual(parts,expected.partitions);
assert.equal(nodes,expected.nodes);
assert.equal(words.length,expected.n);
assert.equal(createHash('sha256').update(bytes).digest('hex'),expected.h);
console.log(JSON.stringify({nodes,physical_words:words.length,sha256:expected.h}));
