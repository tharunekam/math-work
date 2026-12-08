/** Exhaust the physical 23-site suffixes, from bit zero to bit 22 inclusive. */
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const reference = JSON.parse(readFileSync(new URL('./rank-counts.json', import.meta.url), 'utf8'));
const pop = new Uint8Array(65536);
for (let mask = 1; mask < pop.length; mask++) {
  pop[mask] = pop[mask >>> 1] + (mask & 1);
}
const counts = Array(24).fill(0);
const highest = [];
for (let mask = 0; mask < 2 ** 23; mask++) {
  let progression = false;
  for (let d = 1; d <= 7; d++) {
    const hits = mask & (mask >>> d) & (mask >>> (2 * d)) & (mask >>> (3 * d));
    if (hits !== 0) {
      progression = true;
      break;
    }
  }
  if (progression) continue;
  const selected = pop[mask & 65535] + pop[mask >>> 16];
  counts[selected]++;
  if (selected === 14) highest.push(mask);
}
assert.deepEqual(counts, reference.counts);
assert.deepEqual(highest, reference.rank_14_masks);
assert.equal(counts.reduce((sum, value) => sum + value, 0), reference.total_progression_free);
assert.deepEqual(counts.slice(8, 15).map(n => Math.ceil(n / reference.window_width)), reference.rank_pages_8_through_14);
console.log(JSON.stringify({ examined: 2 ** 23, progressionFree: reference.total_progression_free,
  ranks8Through14: counts.slice(8, 15), rank14: highest, pagesForRanks8Through14: reference.rank_pages_8_through_14 }));
