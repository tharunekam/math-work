#!/usr/bin/env node
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const model = require('./verify.cjs');
const seeds = model.seeds();
const sums = { reps: 0, baselive: 0, G: 0, SS: 0, tests: 0, vis: 0, closed: 0, shortok: 0, bareFull: 0 };
let cutoffs = 0, survivors = 0;
const cases = [];
for (let first = 0; first < seeds.length; first += 5) {
  const last = first + 4;
  const label = x => String(x).padStart(3, '0');
  const name = 'pairs-' + label(first) + '-' + label(last) + '.json';
  const rows = JSON.parse(fs.readFileSync(path.join(__dirname, 'receipts', name), 'utf8'));
  assert.equal(rows.length, 5);
  for (let j = 0; j < rows.length; j++) {
    const r = rows[j];
    assert.deepEqual([r.f0, r.f1], seeds[first+j]);
    assert.equal(r.reps, 300);
    for (const k of Object.keys(sums)) {
      assert(Number.isSafeInteger(r[k]) && r[k] >= 0);
      sums[k] += r[k];
    }
    cutoffs += r.cuts.length;
    survivors += r.witnesses.length;
    cases.push([r.f0, r.f1]);
  }
}
assert.equal(cases.length, 200);
assert.equal(new Set(cases.map(x => x.join(','))).size, 200);
assert.equal(cutoffs, 0);
assert.equal(survivors, 0);
assert.equal(sums.bareFull, 0);
assert.equal(sums.vis, 0);
process.stdout.write(JSON.stringify({normalizedCases: cases.length, sums, cutoffs, survivors}, null, 2)+'\n');
