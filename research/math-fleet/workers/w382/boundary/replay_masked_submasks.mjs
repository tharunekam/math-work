/** Count all distinct physical availability masks dominated by the original checked table. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';

const read = path => readFileSync(new URL(path, import.meta.url));
const directory = 'matrix/central-compatibility/';
const raw = read(directory + 'masked-partitions.tsv');
const manifest = JSON.parse(read(directory + 'masked-partitions.json'));
assert.equal(createHash('sha256').update(raw).digest('hex'), manifest.assignment_sha256);
const limit = 2**22;
const listed = new Uint8Array(limit);
for (const line of raw.toString('ascii').trimEnd().split('\n')) {
  const [mask] = line.split('\t').map(Number);
  assert(mask >= 0 && mask < limit && listed[mask] === 0);
  listed[mask] = 1;
}
const below = listed.slice();
for (let bit = 1; bit < limit; bit *= 2) {
  for (let base = 0; base < limit; base += 2 * bit) {
    for (let i = base; i < base + bit; i++) below[i] |= below[i + bit];
  }
}
const banned = numericTriple();
const observed = new Uint8Array(limit);
let total = 0, equal = 0, included = 0;
physicalWords(21, word => {
  const available = (limit - 1) ^ banned(word);
  total++;
  equal += listed[available];
  included += below[available];
  if (below[available]) observed[available] = 1;
});
const sum = bits => bits.reduce((count, value) => count + value, 0);
const result = {directRows:sum(listed),directWords:equal,tableMasks:sum(below),
  included,cells:sum(observed),added:included-equal};
assert.equal(total, 8281508);
assert.deepEqual(result, JSON.parse(read(directory + 'masked-submask-counts.json')));
console.log(JSON.stringify(result));
