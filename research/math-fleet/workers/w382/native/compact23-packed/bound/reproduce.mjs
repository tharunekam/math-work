import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {compactRight,prefixTerm} from './packing.mjs';
import {recoverBlocks} from './verify-blocks.mjs';
import {rightSources} from './emit.mjs';
import {verifyPacked} from '../affine/verify.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
const manifest=JSON.parse(read('manifest.json')), affine=JSON.parse(read('../affine/manifest.json'));
const tsv=read('../affine/rows.tsv'),book=JSON.parse(read('../affine/codebook.json'));
assert.equal(sha(tsv),affine.packed_tsv_sha256);
const records=tsv.trimEnd().split('\n').map(line=>{const [w,n,s]=line.split('\t');return [Number(w),Number(n),s];});
const words=records.map(x=>x[0]),raw=read('PortableContinuations.lean');
assert.equal(sha(JSON.stringify(words)),manifest.catalogue_sha256);
assert.equal(sha(raw),manifest.source_sha256);
const cert=verifyPacked({tables:book,encoded:records},affine.capacities,words);
assert.deepEqual(cert,affine.exact_replay);
const a=raw.indexOf('inductive Prefix where'),b=raw.indexOf('private def geometry : Prefix'),
  c=raw.indexOf('def windowRows :'),d=raw.indexOf('def rows000 :=');
assert(a>0&&b>a&&c>b&&d>c);
const generated=rightSources(raw.slice(0,a),raw.slice(a,b),raw.slice(c,d),book,records,compactRight,prefixTerm);
assert.equal(generated.source,raw);
const checked=recoverBlocks(generated.blocks,records);
assert.deepEqual(checked,manifest.encoded);
assert.equal(Object.entries(generated.modules).length,Object.keys(manifest.modules).length);
for(const [name,src] of Object.entries(generated.modules)){
  assert.equal(sha(src),manifest.modules[name]);writeFileSync(join(process.argv[2],name+'.lean'),src);
}
console.log(JSON.stringify({rows:checked.rows,bits:checked.bits,windows:cert.windows,
  positive_splits:cert.splits,minimum_margin:cert.strict_minimum_margin,source_sha256:sha(raw)}));
