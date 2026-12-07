import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {makeSources} from './partition-source.mjs';

const dir = process.argv[2];
assert.ok(dir, 'pass the destination directory');
mkdirSync(dir, {recursive:true});
const here = (name) => new URL(name, import.meta.url);
const json = (name) => JSON.parse(readFileSync(here(name), 'utf8'));
const digest = (bytes) => createHash('sha256').update(bytes).digest('hex');
const parts = json('partition.json'), expected = json('source-manifest.json');
const cuts = [], rows = [];
for (const [i, part] of parts.parts.entries()) {
  const bytes = readFileSync(here(part.name));
  assert.equal(digest(bytes),part.sha256);
  cuts.push(...JSON.parse(bytes).trees);
  rows.push(...json('prefix-'+i+'.json').rows);
}
const output = makeSources(cuts, rows);
const modules = {};
for (const [name, block] of Object.entries(output.records)) {
  assert.equal(digest(block.source),expected.parts[name].sha256,name);
  assert.equal(Buffer.byteLength(block.source),expected.parts[name].bytes,name);
  assert.equal(block.exports.length,expected.parts[name].public_roots,name);
  writeFileSync(join(dir,name+'.lean'),block.source);
  modules[name] = block.exports;
}
for(const [i,lane] of output.lanes.entries()) assert.deepEqual({lane:i,...lane},expected.lanes[i]);
assert.equal(digest(output.joined),expected.joined_sha256);
assert.equal(digest(output.sample.source),expected.sample_sha256);
for (const [key,value] of Object.entries(output.summary)) assert.deepEqual(value,expected[key]);
assert.equal(output.summary.whole_nodes,parts.total_nodes + 511);
assert.equal(output.summary.leaf_certificates,parts.total_leaves);
writeFileSync(join(dir,'Exterior5359Calibration.lean'),output.sample.source);
writeFileSync(join(dir,'Exterior5359Complete.lean'),output.joined);
modules.Exterior5359Calibration=output.sample.exports;
modules.Exterior5359Complete=['Erdos142Interval90.Exterior5359.entire_exterior'];
writeFileSync(join(dir,'exports.json'),JSON.stringify(modules,null,2)+'\n');
console.log(JSON.stringify(output.summary));
