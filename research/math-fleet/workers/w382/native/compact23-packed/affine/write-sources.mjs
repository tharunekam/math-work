import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {gunzipChecked,untarChecked,decodeUtf8} from '../archive_recovery.mjs';
import {verifyPacked} from './verify.mjs';
import {affineModules} from './emit.mjs';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const sha=x=>createHash('sha256').update(x).digest('hex');
const manifest=JSON.parse(read('manifest.json')), archive=readFileSync(process.argv[3]);
assert.equal(sha(archive),manifest.archive_sha256);
const data=JSON.parse(decodeUtf8(untarChecked(gunzipChecked(new Uint8Array(archive)))['numeric.json']));
const words=data.rows.filter(row=>row[1]===17).map(row=>row[0]);
const tables=JSON.parse(read('codebook.json')),source=read('rows.tsv');
assert.equal(sha(source),manifest.packed_tsv_sha256);
const encoded=source.trimEnd().split('\n').map(l=>{const [w,n,b]=l.split('\t');return [Number(w),Number(n),b];});
const result=[];
const report=verifyPacked({tables,encoded},manifest.capacities,words,(w,t)=>result.push([w,t]));
assert.deepEqual(report,manifest.exact_replay);
const generated=affineModules(result);
for(const [name,text] of Object.entries(generated.modules)){
  assert.equal(sha(text),manifest.modules[name]);writeFileSync(join(process.argv[2],name+'.lean'),text);
}
assert.equal(Object.keys(generated.modules).length,Object.keys(manifest.modules).length);
console.log(JSON.stringify(report));
