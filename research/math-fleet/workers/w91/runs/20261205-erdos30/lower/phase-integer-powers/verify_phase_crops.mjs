#!/usr/bin/env node
// Replay the literal Lean sources and every crop independently of the Python writer.
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { basename, join } from 'node:path';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';

const dir = process.argv[2];
if (!dir) throw Error('usage: node verify_phase_crops.mjs DIRECTORY');
const hash = b => createHash('sha256').update(b).digest('hex');
const receipt = JSON.parse(readFileSync(join(dir,'phase_crop_replay.json'), 'utf8'));
const names = readdirSync(dir).filter(n => n.endsWith('.lean')).sort();
const get = n => readFileSync(join(dir,n),'utf8');
const sources = new Map();
const crops = new Map();
let differences = 0, sums = 0;

function validate(a) {
  const ds = new Set(), ss = new Set();
  assert(a[0] >= 1);
  for (let i = 0; i < a.length; ++i) {
    if (i) assert(a[i] > a[i-1]);
    for (let j = 0; j <= i; ++j) {
      const sum = a[i]+a[j];
      assert(!ss.has(sum)); ss.add(sum);
      if (i !== j) {
        const diff = a[i]-a[j];
        assert(!ds.has(diff)); ds.add(diff);
      }
    }
  }
  return [ds.size,ss.size];
}

for (const n of names) {
  const s = get(n);
  assert.equal(hash(s), receipt.module_sha256[n.slice(0,-5)]);
  if (!/^PhaseCropSources\d+\.lean$/.test(n)) continue;
  for (const [, label, literal] of s.matchAll(/def (q\d+d\d+c\d+) : List ℕ := \[([\d,\s]+)\]/g)) {
    const marks = literal.split(',').map(x=>Number(x.trim()));
    assert(!sources.has(label));
    assert.equal(marks.length,Number(/^q(\d+)/.exec(label)[1]));
    validate(marks);
    assert(s.includes(`sidon_of_rows (xs := ${label}) (by decide +kernel)`));
    sources.set(label,marks);
  }
}
for (const name of names.filter(n=>/^PhaseCrop\d+To\d+\.lean$/.test(n))) {
  const s = get(name);
  const group = /^PhaseCrop(\d+)To(\d+)/.exec(name).slice(1).map(Number);
  for (const m of Array.from({length:group[1]-group[0]+1},(_,i)=>group[0]+i)) {
    const mth = new RegExp(`theorem size${m} : sizeBound ${m} :=\\s+size_of_crop (q\\d+d\\d+c\\d+) ${m} (\\d+) (\\d+) (\\w+)_sidon\\s+\\(by rfl\\) \\(by decide \\+kernel\\)`).exec(s);
    assert(mth);
    const [,label, k, shift, cert] = mth;
    assert.equal(label,cert);
    assert(s.includes(`  · exact size${m}\n`));
    const a = sources.get(label).slice(+k,+k+m).map(x=>x-Number(shift));
    assert.equal(a.length,m); assert.equal(a[0],1);
    assert(a.at(-1) <= (m-1)**2-5);
    const [ds, ss] = validate(a);
    differences += ds; sums += ss;
    assert(!crops.has(m)); crops.set(m,[label,+k,+shift,a.at(-1)]);
  }
}
assert.deepEqual([...crops.keys()].sort((a,b)=>a-b),Array.from({length:114},(_,i)=>i+200));
for (const row of receipt.crops) {
  assert.deepEqual(crops.get(row.size),[row.source,row.start,row.offset,row.width]);
}
assert.equal(sources.size,receipt.source_count); assert.equal(differences,receipt.integer_differences_checked);
assert.equal(sums,receipt.integer_unordered_sums_checked);
const range = get('PhaseCrops200To313.lean');
for (const name of names.filter(n=>/^PhaseCrop\d+To\d+\.lean$/.test(n))) {
  const [,a,b] = /^PhaseCrop(\d+)To(\d+)/.exec(name);
  assert(range.includes(`import ${name.slice(0,-5)}\n`));
  assert(range.includes(`exact block${a}_${b} m`));
}
const theorem = get('PhaseCropInterval.lean');
assert(theorem.includes('W91.FiniteSidonFamily.all_sizes m hl h'));
assert(theorem.includes('20 ≤ N') && theorem.includes('N ≤ 97963'));
let old = 0, extra = 0;
for (let n = 20; n <= 97963; ++n) {
  const m = Math.floor(Math.sqrt(n+5))+1;
  assert((m-1)**2 - 5 <= n && 6 <= m && m <= 313);
  if (m < 200) ++old;
  else { assert(crops.has(m)); ++extra; }
}
console.log(JSON.stringify({
  verifier:basename(fileURLToPath(import.meta.url)), verifier_sha256:hash(readFileSync(fileURLToPath(import.meta.url))),
  source_rulers:sources.size, lean_modules:names.length, sizes:crops.size,
  positive_differences:differences, unordered_sums:sums,
  prior_interval_lengths:old, new_interval_lengths:extra, total_interval_lengths:old+extra,
  prime_archive_sha256:receipt.archive_sha256,
  generation_manifest_sha256:hash(readFileSync(join(dir,'phase_crop_replay.json')))
},null,2));
