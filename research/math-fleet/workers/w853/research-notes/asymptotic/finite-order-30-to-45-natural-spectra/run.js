'use strict';

const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const natural = require('./natural-spectrum');
const core = require('./certified-two-mode');
const eigenvalues = require('./reflected-eigenvalues');
const scales = require('./natural-scale');
const reflection = require('./reflection-scale');
const ladder = require('./exact-natural-ladder');

function read(file) {
  return JSON.parse(fs.readFileSync(path.join(__dirname, file), 'utf8'));
}

const permanentRows = read('../../../arithmetic/natural-normalized-21-169.json').rows;
const cofactorRows = read('../../../arithmetic/exact-cofactor-lags-21-60.json');
const expected = read('receipts.json');
for (const row of expected) {
  const n = row.order;
  const original = permanentRows.find(entry => entry.order === n);
  assert.deepEqual(original, row.natural);
  assert.equal(cofactorRows.find(entry => entry.order === n).naturalPermanent, original.permanent);
  assert.deepEqual(reflection.panel(n), row.reflection);
  const actual = ladder.panel(n, reflection.bound, BigInt(original.normalizedUpper), row.reflection.finalThreshold);
  assert.deepEqual(actual, row.exactLadder);
  const spec = natural.calculate(n, core, eigenvalues, scales.integerScales);
  assert.deepEqual(spec, row.spectral);
  console.log(JSON.stringify({order: n, cutoff: actual.evenFrom,
    independentRoots: spec.axes.axes.reduce((sum, axis) => sum + axis.brackets.length, 0)}));
}
assert.deepEqual(expected.map(r => r.order), Array.from({length: 16}, (_, i) => 30 + i));
