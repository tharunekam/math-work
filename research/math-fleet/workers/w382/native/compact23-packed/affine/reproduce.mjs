import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {gunzipChecked,untarChecked,decodeUtf8} from '../archive_recovery.mjs';
import {rightBlocked} from '../supports/right-capacity.mjs';
import {fractionalRight,conditionalCover,toAffineCertificate,compressAffine} from './optimize.mjs';
import {packAffines} from './pack.mjs';
const read=s=>readFileSync(new URL(s,import.meta.url));
const sha=x=>createHash('sha256').update(x).digest('hex');
const manifest=JSON.parse(read('manifest.json'));
const archive=read('../numeric-certificate-data.tar.gz');
assert.equal(sha(archive),manifest.archive_sha256);
const data=JSON.parse(decodeUtf8(untarChecked(gunzipChecked(new Uint8Array(archive)))['numeric.json']));
const caps=manifest.capacities,results=[];
for(const [word,b] of data.rows)if(b===17) {
  const available=((1n<<45n)-1n)^rightBlocked(BigInt(word));
  const root=fractionalRight(word,available,caps);
  const full=conditionalCover(word,17,caps,root);
  results.push(compressAffine(toAffineCertificate(full,caps)));
}
const packed=packAffines(results);
assert.deepEqual(packed.tables,JSON.parse(read('codebook.json')));
const tsv=packed.encoded.map(row=>row.join('\t')).join('\n')+'\n';
assert.equal(sha(tsv),manifest.packed_tsv_sha256);
console.log(JSON.stringify({rows:results.length,sha256:sha(tsv)}));
