/** Exhaust all 23-site thirteen-point masks and their unique exceptional dense fibre. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {numericTriple} from '../boundary/prefix_maxima.mjs';
import {maskCapacities} from './catalogue_search.mjs';
import {physicalWords} from './physical_words.mjs';
import {makeRightSearch} from './right_continuation.mjs';

const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const table = path => read(path).trimEnd().split('\n').map(line => line.split('\t').map(Number));
const caps = JSON.parse(read('maxima-through-45.json')).caps;
const search = makeRightSearch(caps, maskCapacities(20), numericTriple());
const rows = table('sharp-tail13.tsv'), exceptional = table('sharp-tail13-exception.tsv');
const words = [], frequency = new Map();
physicalWords(21, w => {
  const tail = Math.floor(w / 2**22);
  if (tail.toString(2).split('1').length - 1 === 13) {
    frequency.set(tail, (frequency.get(tail) ?? 0) + 1);
    if (tail === 2999143) words.push(w);
  }
});
const tails = [], pop = new Uint8Array(2**23);
for (let mask = 1; mask < pop.length; mask++) {
  pop[mask] = 1 + pop[mask & (mask - 1)];
  if (pop[mask] !== 13) continue;
  let free = true;
  for (let d = 1; 3*d < 23; d++) {
    if (mask & (mask >>> d) & (mask >>> (2*d)) & (mask >>> (3*d))) { free = false; break; }
  }
  if (free) tails.push(mask);
}
assert.deepEqual(rows.map(r => r[0]), tails);
assert.deepEqual(exceptional.map(r => r[0]), words);
assert.equal(tails.length, 1186);
assert.equal(words.length, 186);
function exact(left, maximum, witness, visits) {
  assert.equal(witness.toString(2).split('1').length - 1, maximum);
  const full = BigInt(left) | (BigInt(witness) << 45n);
  for (let d = 1n; 3n*d < 90n; d++) assert.equal(full & (full>>d) & (full>>(2n*d)) & (full>>(3n*d)), 0n);
  const upper = search(left, Infinity, maximum+1);
  assert.equal(upper.witness, null);
  assert.equal(upper.limited, false);
  assert.equal(upper.nodes, visits);
}
const histogram = {}, counts = {};
for (const [tail, number, limit, witness, visits] of rows) {
  assert.equal(number, frequency.get(tail));
  exact(tail * 2**22, limit, witness, visits);
  histogram[limit] = (histogram[limit] ?? 0)+1;
  counts[limit] = (counts[limit] ?? 0)+number;
}
for (const [left,limit,witness,visits] of exceptional) exact(left,limit,witness,visits);
assert.deepEqual(histogram,{17:152,18:905,19:128,20:1});
assert.deepEqual(counts,{17:34657,18:213747,19:26430,20:186});
assert.equal(Math.max(...exceptional.map(r=>r[1])),17);
console.log(JSON.stringify({tails:tails.length, histogram, counts, exceptional:words.length}));
