import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function decode(record, encoded, digest) {
  if (encoded.length !== record.packed_bytes || digest(encoded) !== record.packed_sha256) throw Error('Corrupt encoded mask');
  const out = new Uint8Array(record.raw_bytes);
  let p = 0, q = 0, bits = 0;
  while (p < encoded.length) {
    const code = encoded[p++], n = 1+(code&127);
    if (q+n > out.length) throw Error('Run exceeds raw mask boundary');
    if (code & 128) {
      if (p === encoded.length) throw Error('Truncated constant run');
      out.fill(encoded[p++], q, q+n);
    } else {
      if (p+n > encoded.length) throw Error('Truncated literal run');
      out.set(encoded.subarray(p,p+n),q);
      p += n;
    }
    q += n;
  }
  if (q !== out.length || digest(out) !== record.sha256) throw Error('Raw mask fingerprint mismatch');
  for (let x of out) while (x) { x &= x-1; bits++; }
  if (bits !== record.popcount) throw Error('Raw mask population mismatch');
  return out;
}

function checkOverlay(records, readBytes, digest) {
  const [common, one, two] = records.map(r => decode(r,readBytes(r.packed_base64),digest));
  const a=new Uint8Array(common.length), b=new Uint8Array(common.length);
  for (let i=0; i<common.length; i++) {
    if ((common[i]&one[i]) || (common[i]&two[i]) || (one[i]&two[i])) throw Error('Masks not disjoint');
    a[i] = common[i] | one[i];
    b[i] = common[i] | two[i];
  }
  const result=[digest(a),digest(b)];
  if (result.some((h,i)=>h!==records[0].absolute_primary_sha256[i])) throw Error('Primary fingerprint mismatch');
  if (records[0].absolute_primary_popcounts.some((v,i)=>v!==records[0].popcount+records[i+1].popcount)) throw Error('Primary population mismatch');
  return result;
}

const names=['common','primary-1660-xor','primary-1664-xor'];
const records=names.map(n=>JSON.parse(readFileSync(new URL('./snapshot-1468653-'+n+'.json',import.meta.url))));
const primary_sha256=checkOverlay(records,s=>Buffer.from(s,'base64'),b=>createHash('sha256').update(b).digest('hex'));
console.log(JSON.stringify({common:records[0].popcount,primary:records[0].absolute_primary_popcounts,primary_sha256}));
