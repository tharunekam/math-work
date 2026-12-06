/** Reproduce the 72 positive supports, their right-side searches and their physical coverage. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {maskCapacities} from './catalogue_search.mjs';
import {physicalWords} from './physical_words.mjs';
import {numericTriple} from '../boundary/prefix_maxima.mjs';

import {makeRightSearch} from './right_continuation.mjs';

function bitsOf(word) {
  return Array.from({length:45},(_,i)=>i).filter(i => Math.floor(word / 2 ** i) % 2);
}
function minimize(word, search, budget) {
  let current = word, totalNodes = 0, limitHits = 0;
  const starting = search(word, budget);
  if (starting.limited || starting.witness !== null) throw Error('complete 21-point input needed');
  const witnesses = new Map();
  let changed;
  do {
    changed = false;
    for (const bit of bitsOf(current)) {
      if (witnesses.has(bit)) continue;
      const result = search(current - 2 ** bit, budget);
      totalNodes += result.nodes;
      if (result.limited) limitHits++;
      else if (result.witness === null) { current -= 2 ** bit; changed = true; }
      else witnesses.set(bit, result.witness);
    }
  } while (changed);
  const final = search(current, budget);
  if (final.limited || final.witness !== null) throw Error('unverified terminal support');
  const minimality = [];
  for (const bit of bitsOf(current)) {
    if (witnesses.has(bit)) { minimality.push([bit, witnesses.get(bit)]); continue; }
    const r = search(current - 2 ** bit, budget);
    totalNodes += r.nodes;
    if (r.limited) limitHits++;
    else if (r.witness !== null) minimality.push([bit, r.witness]);
    else throw Error('terminal support remained reducible');
  }
  return {anchor: current, nodes: final.nodes, inputNodes: starting.nodes,
    selected: bitsOf(current).length, probes: totalNodes, limitHits, minimality};
}

function central20(minimums) {
  const blocked = new Uint8Array(2 ** 20);
  for (const {core} of minimums) {
    let reflected = 0;
    for (let i = 0; i < 20; i++) reflected = 2 * reflected + ((core >>> i) & 1);
    blocked[reflected] = 1;
  }
  for (let step = 1; step < blocked.length; step *= 2)
    for (let first = step; first < blocked.length; first += 2 * step)
      for (let i = first; i < first + step; i++) blocked[i] |= blocked[i - step];
  return blocked;
}

const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url)));
const reference = read('./positive-continuation-supports.json');
const old = central20(read('../boundary/matrix/central-compatibility/20.json').minimal);
const search = makeRightSearch(read('./maxima-through-45.json').caps, maskCapacities(20), numericTriple());
const supports = reference.supports.map(({input, certificate}) => {
  const actual = minimize(input, search, reference.budget);
  assert.deepEqual(actual, certificate);
  return {lo:actual.anchor | 0, hi:Math.floor(actual.anchor / 2 ** 32), hits:0, added:0, assigned:0};
});
let previousHigh = -1, active = [], prior = 0, union = 0, added = 0, rows = 0, incidences = 0;
const skipped = [], perKey = new Uint32Array(4096);
physicalWords(21, word => {
  const oldCase = old[Math.floor(word / 2 ** 25)];
  prior += oldCase;
  if (!oldCase && rows % 1024 === 277) skipped.push(word);
  const hi = Math.floor(word / 2 ** 32), lo = word | 0;
  if (hi !== previousHigh) { active = supports.filter(s => (hi & s.hi) === s.hi); previousHigh = hi; }
  let found = false;
  for (const support of active) {
    if ((lo & support.lo) !== support.lo) continue;
    support.hits++; incidences++;
    if (!oldCase) support.added++;
    if (!found) support.assigned++;
    found = true;
  }
  if (found) { union++; perKey[word % 4096]++; if (!oldCase) added++; }
  rows++;
});
const seeds = Array.from({length:72}, (_,i) => skipped[Math.floor((i + .5) * skipped.length / 72)]);
assert.deepEqual(seeds, reference.supports.map(s => s.input));
assert.deepEqual([rows, prior, union, added, incidences], [8281508, reference.prior, reference.covered,
  reference.beyond_central20, reference.incidences]);
assert.deepEqual(Array.from(perKey), reference.keys);
supports.forEach((s,i) => assert.deepEqual([s.hits,s.added,s.assigned],
  [reference.supports[i].covered,reference.supports[i].beyond_central20,reference.supports[i].assigned]));
console.log(JSON.stringify({physical:rows, supports:supports.length, prior, union, added, incidences}));
