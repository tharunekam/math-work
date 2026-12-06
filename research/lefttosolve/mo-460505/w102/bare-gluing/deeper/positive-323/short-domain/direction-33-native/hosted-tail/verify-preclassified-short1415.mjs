import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {prepareAugmented} from '../augmented-intersections/verify-augmented-leaves.mjs';
import {verifyMarkedLeaf} from '../fragment-intersection/verify-fragment-contradiction.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const bytes=name=>readFileSync(new URL(name,import.meta.url));
const sha=b=>createHash('sha256').update(b).digest('hex');
const primary=1664, E=prepareAugmented(primary), catalogue=read('../primary-1664-native-35.json').cases,
 request=read('./requests/first-census.json'),digest=sha(bytes('./requests/first-census.json')),
 reduction=read('../partial-signed-physical-obstructions.json').proofs.find(r=>r.primary===1664&&r.case_index===75);
assert.deepEqual(reduction.antecedents,[[1415,0]]);
const original=read('../'+reduction.source);
assert.equal(sha(E.bare),original.partial_geometry);
const mask=read('../all-native-conditional-mask.json');
const input=Buffer.from(mask.packed_base64,'base64'),negative=new Uint8Array(mask.raw_bytes);let i=0,j=0;
while(i<input.length){const h=input[i++],n=(h&127)+1;if(h>=128)negative.fill(input[i++],j,j+n);else{negative.set(input.subarray(i,i+n),j);i+=n;}j+=n;}
assert.equal(sha(negative),mask.mask_sha256);assert.equal(j,negative.length);
const replay=verifyMarkedLeaf({...E,negative,secondary:[[1415,0]]},original.proof);
assert.deepEqual(replay,reduction.replay);
for(const path of process.argv.slice(2)){
 const item=JSON.parse(readFileSync(path)),r=item.result,q=r.native_index;
 assert.equal(item.request_sha256,digest);assert.equal(item.science_commit,request.science_commit);
 assert.equal(r.proof_format,'scoped-existing-signed-reduction-v1');assert.equal(r.sample,323);assert.deepEqual(r.condition,[1297,33]);assert.equal(r.primary_template,1664);
 assert.ok(request.indices.includes(q)&&[83,86,87].includes(q));assert.equal(r.status,'excluded');assert.equal(catalogue[q].outcome,'retained');
 assert.equal(new Map(catalogue[q].cells).get(1415),0);assert.deepEqual(catalogue[q].unconditioned_row,r.original_native);
 assert.deepEqual(r.certificate.reduced_hypotheses,[[1415,0]]);assert.deepEqual(r.certificate.physical_trace,original.proof);
 assert.equal(r.certificate.physical_flags,original.partial_geometry);assert.equal(r.certificate.prior_signed_mask,mask.mask_sha256);
 assert.deepEqual(r.replay,replay);console.log(JSON.stringify({index:q,native:r.original_native,necessary_short:1415,replay}));
}
