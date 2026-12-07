import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {coverMaximizers} from './cover.mjs';
import {generateCoverModules} from './generate.mjs';
import {verifyCover} from './verify.mjs';
import {intervalTree} from '../right-capacity.mjs';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const hash=s=>createHash('sha256').update(s).digest('hex');
const data=JSON.parse(read('classification.json'));
assert.deepEqual(coverMaximizers(data.seed,data.wanted,data.words),data);
const replay=verifyCover(data);
const second=JSON.parse(read('../sixteen-upper15.json'));
assert.deepEqual(intervalTree(data.seed,15),second);
const out=generateCoverModules(data);
const records=Object.entries(out.modules).map(([module,source])=>{
  writeFileSync(join(process.argv[2],module+'.lean'),source);
  return {module,sha256:hash(source),bytes:Buffer.byteLength(source)};
});
const expected=JSON.parse(read('sources.json'));
assert.deepEqual(records,expected);
console.log(JSON.stringify({replay,independent_interval_nodes:second.nodes,
  pieces:out.units,joins:out.joins,batches:out.batches.length,sources:records.length}));
