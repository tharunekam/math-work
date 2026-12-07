import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {compilePositiveCases} from './compile-positive.mjs';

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
const result=compilePositiveCases(regions);
assert.deepEqual(result.statistics,manifest.statistics);
assert.deepEqual(result.lanes,manifest.lanes);
const exports={};
for(const [name,part] of Object.entries(result.modules)) {
  assert.equal(digest(part.source),manifest.parts[name].sha256);
  assert.equal(part.exports.length,manifest.parts[name].exported);
  writeFileSync(join(build,name+'.lean'),part.source);exports[name]=part.exports;
}
assert.equal(digest(result.complete),manifest.complete_sha256);
assert.equal(digest(result.sample),manifest.sample_sha256);
writeFileSync(join(build,'Positive5559Calibration.lean'),result.sample);
exports.Positive5559Calibration=[result.sample_export];
writeFileSync(join(build,'Positive5559Complete.lean'),result.complete);
exports.Positive5559Complete=['Erdos142Interval90.Positive5559.upper'];
writeFileSync(join(build,'exports.json'),JSON.stringify(exports,null,2)+'\n');
console.log(JSON.stringify(result.statistics));
