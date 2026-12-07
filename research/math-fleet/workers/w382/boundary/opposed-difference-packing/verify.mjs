import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const source = readFileSync(new URL('OpposedDifferencePacking.lean', import.meta.url), 'utf8');
const samples = [...source.matchAll(/^  ⟨(\d+),\[([\d,]+)\]⟩/gm)].map(([,w,ds]) =>
  ({word: BigInt(w), steps: ds.split(',').map(Number)}));
assert.equal(samples.length, 13);
const reserved = new Set(), records = [];
for (const {word, steps} of samples) {
  assert(word >= 0n && word < 2n ** 90n);
  const sites = Array.from({length:90}, (_,i) => Boolean((word >> BigInt(i)) & 1n));
  assert.equal(sites.slice(0,45).filter(Boolean).length, 21);
  assert.equal(sites.slice(45).filter(Boolean).length, 20);
  const present = [];
  for (let a=0; a<90; a++) {
    for (let d=1; a+3*d<90; d++) {
      if ([a,a+d,a+2*d,a+3*d].every(i => sites[i])) {
        assert(a+d<45 && a+2*d>=45);
        present.push([a,d]);
      }
    }
  }
  // Recompute the entire progression set independently by bit intersections.
  for (let d=1; 3*d<90; d++) {
    const k = BigInt(d);
    const hits = word & (word >> k) & (word >> (2n*k)) & (word >> (3n*k));
    const fromStarts = present.filter(p => p[1] === d)
      .reduce((mask,[a]) => mask | (1n << BigInt(a)), 0n);
    assert.equal(hits, fromStarts);
  }
  assert.deepEqual([...new Set(present.map(p => p[1]))].sort((a,b)=>a-b), steps);
  assert(steps.length);
  for (const d of steps) { assert(!reserved.has(d)); reserved.add(d); }
  records.push({word:String(word),steps,progressions:present});
}
console.log(JSON.stringify({lower_bound:records.length,number_of_differences:reserved.size,
  source_sha256:createHash('sha256').update(source).digest('hex'),physical_boards:records},null,2));
