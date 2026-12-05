import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { inflateSync } from 'node:zlib';
import { replay } from './verify-conditional-exterior-sums.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const read = filename => JSON.parse(readFileSync(join(here, filename)));
const [inputGroups, signedFile, work] = process.argv.slice(2);
if (!work) throw Error('Usage: node prepare-conditional-triple-input.mjs canonical-groups.bin signed-616594.bin work-directory');
const n = 2187;
const raw = readFileSync(inputGroups);
const labels = new Uint32Array(raw.buffer, raw.byteOffset, raw.length/4);

// The replay validates the input labels, reconstructs the 89 new equalities,
// and leaves the supplied label vector in its canonical physical form.
replay(labels, readFileSync(signedFile), read('universal-conditional-separations-prefix.json'),
  read('universal-conditional-separations-prefix-mask.json'), read);
assert.equal(createHash('sha256').update(raw).digest('hex'),
  '00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981');
const state = new Uint8Array(labels.length);
const exterior = inflateSync(Buffer.from(read('general-pair-exteriors.json').bitmask_zlib_base64,'base64'));
for (let i = 0; i < labels.length; i++) {
  if ((exterior[i>>3] >> (i&7)) & 1) state[labels[i]] = 2;
}
const second = read('general-pairs-second-census.json');
const third = read('general-pairs-third-census.json');
for (const dataset of [second.plane_identity_obstructions, second.shared_condition_obstructions,
  third.conditional_shared_line_rejections, third.affine_and_native_rejections]) {
  for (const [c] of dataset) state[labels[c]] = 2;
}
const fragmentBuffer = inflateSync(Buffer.from(read('nonvector-fragments.json').data, 'base64'));
const fragments = JSON.parse(fragmentBuffer).map(row => row[1]);
for (const [f,X] of fragments.entries()) for (const x of X) {
  const c = labels[f*n+x];
  assert.notEqual(state[c],2);
  state[c] = 1;
}
let negative = 0, positive = 0;
for (const c of labels) {
  if (state[c] === 2) negative++;
  if (state[c] === 1) positive++;
}
assert.deepEqual([positive,negative],[18225,439636]);

const add = (a,b) => a || b ? (a+b)%3 + 3*add(Math.floor(a/3),Math.floor(b/3)) : 0;
const defects = new Int16Array(n).fill(-1);
defects[1] = defects[2] = 0;
const sample = read('direct-census.json').sample_record;
for (const triangle of sample.specification) {
  const points = triangle.map((j,i) => 3 * sample.rows[j].reduce((a,b) => 3*a+b,0) +
    (sample.phases[j]+Number(i===2))%3);
  const t = add(points[0],add(points[1],points[2]));
  for (const x of points) for (const y of points) if (x !== y) {
    const d = add(x,add(y,y));
    assert(defects[d] === -1 || defects[d] === t);
    defects[d] = t;
  }
}
const nonshort = Buffer.alloc(n);
for (const d of [...read('nonvector-forbidden-sums.json').nonshort_inputs_including_native_arms,
  443,326,1058,484,52]) nonshort[d] = 1;
const packed = Buffer.alloc(2*n);
for (let i = 0; i < n; i++) packed.writeInt16LE(defects[i],2*i);
const chunks = [packed,nonshort];
for (const points of fragments) {
  const row = Buffer.alloc(2*(1+points.length));
  [points.length,...points].forEach((v,i) => row.writeUInt16LE(v,2*i));
  chunks.push(row);
}
mkdirSync(work,{recursive:true});
writeFileSync(join(work,'geometry.bin'),Buffer.concat(chunks));
writeFileSync(join(work,'after-flags.bin'),state);
writeFileSync(join(work,'after-labels.bin'),raw);
console.log(JSON.stringify({mandatory_coordinates:positive, exterior_coordinates:negative, labels:labels.length}));
