'use strict';

const assert = require('node:assert/strict');
const { integerPolynomials } = require('../verify_eight_seven_chords.js');
const { realAlgebraicBoxes } = require('../two_triangle_real_algebraic.js');
const { scaledPentagonKernel } = require('./scaled-kernel.js');
const { pentagonRealField } = require('./real-radical-field.js');
const { lowPentagonBank } = require('./low-spoke-sites.js');
const { lowBankInputs } = require('./low-bank-inputs.js');
const { highWithOnlyBank } = require('./high-bank-only.js');
const { twoHighPentagons } = require('./two-high-palettes.js');
const { pentagonSharedConics } = require('./high-axial-conics.js');
const { sharedConicRoots } = require('./high-axial-supports.js');

const K = scaledPentagonKernel();
const F = integerPolynomials();
const distinct = twoHighPentagons(K);
assert.equal(distinct.maximum, 7);
const bank = lowPentagonBank(K, F, realAlgebraicBoxes, pentagonRealField);
const bankCases = highWithOnlyBank(bank, lowBankInputs(bank));
assert.equal(bankCases.length, 2);
assert.equal(bankCases.reduce((n, row) => n + row.sets, 0), 10);
assert.ok(bankCases.every(row => row.highTriples.length <= 4));
const charts = pentagonSharedConics(K, F);
assert.equal(charts.length, 6);
const totals = charts.map((chart, i) => {
  const supports = sharedConicRoots(K, F, chart);
  const bin = {supports: supports.length, roots: 0, lower: 0, pole: 0,
    incompatible: 0, seven: 0, eight: 0, maximum: 0, large: 0};
  for (let j = 0; j < supports.length; j += 8) {
    const rows = require('./high-final/c' + i + '-' + j + '.json');
    assert.deepEqual(rows.map(row => row.f), supports.slice(j, j+8));
    for (const {f, out} of rows) {
      const count = realAlgebraicBoxes(f.split(',').map(BigInt), F, 100).boxes.length;
      assert.deepEqual(out.map(v => v.root), Array.from({length: count}, (_, k) => k));
      bin.roots += count;
      for (const result of out) {
        if (result.lower) bin.lower++;
        else if (result.pole) bin.pole++;
        else if (result.seedFails) bin.incompatible++;
        else {
          assert.ok([7, 8].includes(result.hues));
          bin[result.hues === 7 ? 'seven' : 'eight']++;
          bin.maximum = Math.max(bin.maximum, result.maximum);
          bin.large += result.large.length;
        }
      }
    }
  }
  assert.ok(bin.maximum <= 11 && bin.large === 0);
  return bin;
});
assert.deepEqual(totals, require('./high-axial-outcomes.json'));
console.log(JSON.stringify({distinctMaximum: distinct.maximum, bankCases, totals}));
