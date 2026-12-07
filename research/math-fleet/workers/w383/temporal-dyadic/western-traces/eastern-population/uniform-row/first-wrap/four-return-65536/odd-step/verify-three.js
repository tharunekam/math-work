'use strict';

const assert = require('node:assert/strict');
const stored = require('../../three-return-census/three-section.json');
const {analyze} = require('../../three-return-census/section-graph.js');
const scalar = require('../../three-return-census/section-scalar.js');

for (const [lag, reachable, continuing, width] of stored.rows) {
  const result = analyze(lag, 2);
  assert.deepEqual([result.reachable, result.continuing, result.firstImpossibleWidth],
    [reachable, continuing, width]);
  if (width === null) {
    assert.equal(lag, 4);
    assert.deepEqual(result, stored.lagFour);
  } else {
    assert.equal(scalar.treeWidth(lag, 2, width), width);
  }
}
assert.equal(stored.rows.length, 1024);
assert(stored.rows.every((row, i) => row[0] === i + 1));
assert.deepEqual(scalar.liveFour(), stored.independentLagFour);
assert.deepEqual(scalar.pulseOrbitSeven(), stored.pulseOrbitSeven);
assert.deepEqual([scalar.physicalFour(8), scalar.physicalFour(9)], stored.physicalLagFour);
const allUnits = require('./all-odd-units.js');
for (const row of require('./three-section-all-units.json')) {
  assert.deepEqual(allUnits.check(row.rank, 2), row);
}
console.log('Verified 1,024 lag graphs, 1,023 independent finite widths, the unique periodic word and the singleton checks.');
