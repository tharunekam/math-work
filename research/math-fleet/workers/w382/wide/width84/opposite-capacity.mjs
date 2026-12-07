import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {halfCatalogue} from './enumerate.mjs';
import {maskCapacities} from '../../census/catalogue_search.mjs';

function oppositeBounds(capacity) {
  const half = 42, block = 21, size = 2 ** block, full = size - 1;
  const rows = [];
  for (let d = 1; 3*d < 84; d++) {
    for (let a = 0; a+2*d < half && a+3*d < 84; a++) {
      const end = a+3*d-half;
      if (end < 0) continue;
      let lo = 0, hi = 0;
      for (const j of [a, a+d, a+2*d]) {
        if (j < block) lo |= 1 << j;
        else hi |= 1 << (j-block);
      }
      rows.push([lo, hi, end < block ? 1 << end : 0, end >= block ? 1 << (end-block) : 0]);
    }
  }
  const evens = new Uint16Array(size), odds = new Uint16Array(size);
  for (let w = 1; w < size; w++) {
    evens[w] = (evens[w >>> 2] << 1) | (w & 1);
    odds[w] = (odds[w >>> 2] << 1) | ((w >>> 1) & 1);
  }
  return function upper(word) {
    const lo = word % size, hi = Math.floor(word / size);
    let openL = full, openH = full;
    for (const [a,b,x,y] of rows) if ((a & lo) === a && (b & hi) === b) {
      openL &= ~x;
      openH &= ~y;
    }
    const even = evens[openL] | (odds[openH] << 11);
    const odd = odds[openL] | (evens[openH] << 10);
    return [capacity[openL] + capacity[openH], capacity[even] + capacity[odd], openL, openH];
  };
}

const reference = JSON.parse(readFileSync(new URL('opposite-capacity.json', import.meta.url), 'utf8'));
const bound = oppositeBounds(maskCapacities(21));
const counts = {}, histogram = {};
let visited = 0;
halfCatalogue(42, 20, (word, population) => {
  visited++;
  const [contiguous, parity] = bound(word);
  const row = counts[population] ??= {total: 0, contiguous39: 0, combined39: 0, contiguous40: 0, combined40: 0};
  row.total++;
  for (const target of [39, 40]) {
    if (population + contiguous < target) row['contiguous' + target]++;
    if (population + Math.min(contiguous, parity) < target) row['combined' + target]++;
  }
  const key = [population, contiguous, parity].join(',');
  histogram[key] = (histogram[key] ?? 0) + 1;
});
assert.equal(visited, 2878832);
assert.deepEqual(counts, reference.counts);
assert.deepEqual(histogram, reference.histogram);
console.log(JSON.stringify({visited, counts}));
