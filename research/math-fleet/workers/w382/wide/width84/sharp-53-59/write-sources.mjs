import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {compileCases} from './compile-cases.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const digest=s=>createHash('sha256').update(s).digest('hex');
const build=process.argv[2];
if(!build)throw Error('pass a generated-source directory');
mkdirSync(build,{recursive:true});
const manifest=read('source-manifest.json');
const regions=manifest.inputs.map(({name,sha256})=>{
  const raw=readFileSync(new URL(name,import.meta.url));
  assert.equal(digest(raw),sha256);
  return JSON.parse(raw);
});
const result=compileCases(regions);
assert.deepEqual(result.statistics,manifest.statistics);
assert.deepEqual(result.lanes.map((r,lane)=>({lane,...r})),manifest.lanes);
const exports={};
for(const [name,part] of Object.entries(result.modules)) {
  assert.equal(digest(part.source),manifest.parts[name].sha256);
  assert.equal(part.exports.length,manifest.parts[name].public_roots);
  writeFileSync(join(build,name+'.lean'),part.source);exports[name]=part.exports;
}
assert.equal(digest(result.joined),manifest.joined_sha256);
assert.equal(digest(result.pilot.source),manifest.sample_sha256);
writeFileSync(join(build,'Sharp5359Calibration.lean'),result.pilot.source);
exports.Sharp5359Calibration=result.pilot.exports;
writeFileSync(join(build,'Sharp5359Complete.lean'),result.joined);
exports.Sharp5359Complete=['Erdos142Interval90.Sharp5359Parts.upper','Erdos142Interval90.Sharp5359Parts.upper_swapped'];
writeFileSync(join(build,'exports.json'),JSON.stringify(exports,null,2)+'\n');
console.log(JSON.stringify(result.statistics));
