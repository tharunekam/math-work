import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { expected, reconstruct } from './replay.mjs';

// Verify every Lean row and every lower-bound sample against physical site
// coordinates before invoking the ordinary kernel on StepCoverKernel.lean.
const {records} = reconstruct();
const lean = readFileSync(new URL('StepCoverKernel.lean', import.meta.url), 'utf8');
const declaration = /^  ⟨⟨(\d+),(\d+)⟩,(\d+),\[([\d,]*)\]⟩/gm;
const embedded = text => [...text.matchAll(declaration)].map(([, l, r, k, ds]) =>
  [Number(l), Number(r), Number(k), ds ? ds.split(',').map(Number) : []]);
const fields = (s,a,b) => s.slice(s.indexOf(a),s.indexOf(b));
const domain = embedded(fields(lean,'private def records00','def records :'));
assert.deepEqual(domain, records.map(row => [row.left,row.right,row.codes[0],row.codes.slice(1)]));
for (const [name,next] of [['plain','private def erasedSamples'],['erased','def soundPlain']]) {
  const encoded = embedded(fields(lean,'private def '+name+'Samples',next));
  const source = expected[name].lower_witnesses.map(([row,j,ds]) =>
    [records[row].left,records[row].right,j,ds]);
  assert.deepEqual(encoded,source);
}
for (const d of ['plain','robust']) {
  const list = d === 'plain' ? expected.plain.example : expected.erased.example;
  assert(lean.includes('def '+d+' : List Nat := ['+list.join(',')+']'));
}
console.log(JSON.stringify({rows:domain.length, lower_samples:58,
  source_sha256:createHash('sha256').update(lean).digest('hex'), source_bytes:Buffer.byteLength(lean)}));
