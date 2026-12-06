/** Count the original 21-point halves excluded by translating 20-site boundary obstructions. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from './physical_words.mjs';
import {numericTriple} from '../boundary/prefix_maxima.mjs';

const json = path => JSON.parse(readFileSync(new URL(path, import.meta.url), 'utf8'));
const obstructions = json('../boundary/matrix/central-compatibility/20.json');
const capacities = json('maxima-through-45.json').caps;
const expected = json('translated-boundary.json');
const width = obstructions.width;
assert.equal(width, 20);
assert.equal(obstructions.left_demand, 20);
const field = 2 ** width - 1;
const none = 65535;
const cheapest = new Uint16Array(field + 1).fill(none);
const cores = obstructions.minimal.toSorted((a, b) => a.nodes - b.nodes || a.core - b.core);
assert(cores.length < none);
for (const [index, row] of cores.entries()) {
  let physical = 0;
  for (let j = 0; j < width; j++) physical = 2 * physical + ((row.core >>> j) & 1);
  cheapest[physical] = index;
}
for (let bit = 1; bit <= field; bit *= 2) {
  for (let base = bit; base <= field; base += 2 * bit) {
    for (let mask = base; mask < base + bit; mask++) {
      cheapest[mask] = Math.min(cheapest[mask], cheapest[mask - bit]);
    }
  }
}
const forceAbsent = numericTriple();
const centerBefore = Array.from({length: 26}, (_, d) => 2 ** (25-d));
const siteBefore = Array.from({length: 26}, (_, d) => 2 ** (45-d));
const centerAfter = Array.from({length: width}, (_, d) => 2 ** (25+d));
const firstBefore = Array(26).fill(0);
const firstAfter = Array(width).fill(0);
const counts = new Uint32Array(cores.length);
const examples = [];
let total = 0, original = 0, before = 0, after = 0, both = 0;
physicalWords(21, word => {
  total++;
  if (cheapest[Math.floor(word / centerBefore[0])] !== none) {
    original++;
    return;
  }
  let leftPopulation = 0, earlier = 0, later = 0, best = none, offset = 0;
  for (let d = 1; d <= 25; d++) {
    leftPopulation += Math.floor(word / siteBefore[d]) & 1;
    assert(leftPopulation <= capacities[d]);
    if (leftPopulation !== capacities[d]) continue;
    const candidate = cheapest[Math.floor(word / centerBefore[d]) & field];
    if (candidate === none) continue;
    if (!earlier) { earlier = d; firstBefore[d]++; }
    if (candidate < best) { best = candidate; offset = -d; }
  }
  let banned = forceAbsent(word);
  for (let d = 1; d < width && (banned & 1); d++, banned >>>= 1) {
    const candidate = cheapest[Math.floor(word / centerAfter[d])];
    if (candidate === none) continue;
    if (!later) { later = d; firstAfter[d]++; }
    if (candidate < best) { best = candidate; offset = d; }
  }
  if (earlier) before++;
  if (later) after++;
  if (earlier && later) both++;
  if (best !== none) {
    counts[best]++;
    examples[best] ??= [word, offset];
  }
});
const distinct = before + after - both;
const assigned = cores.map((r, index) => ({core: r.core, assigned: counts[index], example: examples[index]}))
  .filter(r => r.assigned).sort((a, b) => b.assigned - a.assigned || a.core - b.core);
assert.equal(assigned.reduce((sum, r) => sum + r.assigned, 0), distinct);
const measurement = {total, original, before, after, both, additional: distinct, combined: original + distinct,
  firstBefore, firstAfter, distinctCores: assigned.length, leading: assigned.slice(0, 8)};
assert.deepEqual(measurement, expected.measurement);
console.log(JSON.stringify(measurement));
