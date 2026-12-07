import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {strict as assert} from 'node:assert';
import {capacities20,construct} from './construct.mjs';
import {replay} from './replay.mjs';

const [directory,...flags]=process.argv.slice(2);
if(!directory)throw Error('usage: node verify.mjs DIRECTORY [--rebuild] [--contexts FILE]');
const file=name=>fs.readFileSync(path.join(directory,name));
const sha=b=>createHash('sha256').update(b).digest('hex');
const meta=JSON.parse(file('manifest.json')),indexBytes=file('index.json'),index=JSON.parse(indexBytes);
assert.equal(sha(indexBytes),meta.index_sha256);
const bytes=Buffer.concat(meta.pages.map(p=>{
  const b=Buffer.from(file(p.file).toString('ascii').trim(),'base64');
  assert.equal(b.length,p.bytes);assert.equal(sha(b),p.sha256);return b;
}));
assert.equal(sha(bytes),meta.binary_sha256);
const cap=capacities20(),result=replay({...index,bytes},cap);
assert.deepEqual(result,meta.replay);
if(flags.includes('--rebuild')){
  const fresh=construct(index.lefts,cap);
  assert.deepEqual(fresh.lefts,index.lefts);assert.deepEqual(fresh.lengths,index.lengths);
  assert.deepEqual(fresh.partitions,index.partitions);assert.equal(sha(fresh.bytes),meta.binary_sha256);
}
const t=flags.indexOf('--contexts');
if(t>=0){
  const words=fs.readFileSync(flags[t+1],'utf8').trim().split(/\r?\n/).map(l=>Number(l.split(/\s+/)[0]));
  assert.equal(words.length,2565);
  assert.deepEqual([...new Set(words)].sort((a,b)=>a-b),index.lefts);
}
console.log(JSON.stringify(result,null,2));
