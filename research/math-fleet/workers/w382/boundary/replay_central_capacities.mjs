/** Replay physical witnesses and classify every free 18-site central word at the 19/20 thresholds. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';

const directory = new URL('matrix/central-compatibility/', import.meta.url);
const read = name => JSON.parse(readFileSync(new URL(name, directory)));
const width = 18;
const size = 2**width;
const allSites = size - 1;

function checkBoard(left, right, population) {
  assert(Number.isSafeInteger(left) && left >= 0 && left < 2**45);
  assert.equal(left.toString(2).replaceAll('0','').length, population);
  const board = BigInt(left) | (BigInt(right) << 45n);
  for (let step = 1n; 3n * step < 90n; step++) {
    assert.equal(board & (board >> step) & (board >> (2n*step)) & (board >> (3n*step)), 0n);
  }
}

function classification(data) {
  const attained = new Uint8Array(size);
  const excluded = new Uint8Array(size);
  for (const {word, left} of data.maximal) {
    checkBoard(left, word, data.left_demand);
    for (let sub = word;; sub = (sub - 1) & word) {
      attained[sub] = 1;
      if (sub === 0) break;
    }
  }
  for (const {core, necessity} of data.minimal) {
    const bits = Array.from({length: width}, (_, i) => i).filter(i => core & (1 << i));
    assert.deepEqual(necessity.map(([i]) => i), bits);
    for (const [i, left] of necessity) checkBoard(left, core ^ (1 << i), data.left_demand);
    const remaining = allSites ^ core;
    for (let more = remaining;; more = (more - 1) & remaining) {
      excluded[core | more] = 1;
      if (more === 0) break;
    }
  }
  return {attained, excluded};
}

const twenty = classification(read('18.json'));
const nineteen = classification(read('18-demand-19.json'));
const result = read('18-capacities.json');
const sharp = new Map(result.capacity18_witnesses.map(({right, left}) => [right, left]));
const frequencies = {18: 0, 19: 0, 20: 0};
for (let word = 0; word < size; word++) {
  let free = true;
  for (let d = 1; 3*d < width; d++) {
    if (word & (word >>> d) & (word >>> (2*d)) & (word >>> (3*d))) free = false;
  }
  if (!free) {
    assert.equal(twenty.attained[word] + nineteen.attained[word], 0);
    continue;
  }
  for (const part of [nineteen, twenty]) assert.equal(part.attained[word] + part.excluded[word], 1);
  assert(twenty.attained[word] <= nineteen.attained[word]);
  const rank = twenty.attained[word] ? 20 : nineteen.attained[word] ? 19 : 18;
  frequencies[rank]++;
  if (rank === 18) {
    assert(sharp.has(word));
    checkBoard(sharp.get(word), word, 18);
    sharp.delete(word);
  }
}
assert.equal(sharp.size, 0);
assert.deepEqual(frequencies, result.capped_capacity_histogram);
for (const population of [21, 22]) {
  let count = 0, blocked = 0;
  const keys = new Set(), rejected = new Set(), histogram = {};
  physicalWords(population, mask => {
    const word = mask % size;
    count++;
    keys.add(word);
    if (!nineteen.excluded[word]) return;
    rejected.add(word);
    blocked++;
    const n = word.toString(2).replaceAll('0', '').length;
    histogram[n] = (histogram[n] ?? 0) + 1;
  });
  assert.deepEqual({width, opposite:19, population, profiles:count, classes:keys.size, blocked,
    blocked_classes:rejected.size, by_central_population:histogram}, result.right_census[population]);
}
console.log(JSON.stringify({scope: result.scope, capped_capacity_histogram: frequencies}));
