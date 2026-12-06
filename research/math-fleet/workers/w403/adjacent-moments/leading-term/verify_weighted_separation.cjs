'use strict';

const assert = require('node:assert/strict');
const {sortedKeys} = require('./separate_odd_factorials.cjs');
const {weightedSeparation, possiblePairs} = require('./weighted_order_separation.cjs');
const {replayLargePair, exactFactorialHeads} = require('./large_order_prefix.cjs');
const {decide} = require('./exact_order_prefix.cjs');
const expected = require('./weighted-separation-27.json');

const keys = sortedKeys(expected.weights.last_order);
const weights = weightedSeparation(expected.weights.last_order, keys);
assert.deepEqual(weights, expected.weights);
const candidates = possiblePairs(weights, keys);
assert.deepEqual(candidates, expected.factorial_neighbors);
const active = candidates.filter(candidate => candidate.exponents.length > 0);
const heads = exactFactorialHeads(active.flatMap(({p,q}) => [p,q]), 2048);
for (const {p,q,kp,kq,exponents} of active) {
  for (const [order,key] of [[p,kp],[q,kq]]) {
    const [lo,hi] = heads[order].map(BigInt);
    const factor = 1n << BigInt(2048 - 61);
    assert.ok(BigInt(key) * factor <= lo && hi <= (BigInt(key) + 2n) * factor);
  }
  // The ordinary cardinality cannot be one modulo three. The other orientation
  // would have the larger order q on the ordinary side.
  assert.equal(q % 3, 1);
  for (const r of exponents) {
    const saved = expected.prefix_replays.find(x => x.ordinary === p && x.minimum_exponent === r);
    assert.ok(saved);
    const result = replayLargePair(p,q,r,heads,saved.precision-100);
    assert.deepEqual(result,saved);
    assert.equal(result.remaining,0);
    const exact = decide(p,q,r,heads,Math.min(345,saved.precision-100));
    assert.deepEqual(exact.stages,result.stages.slice(0,exact.stages.length));
  }
}
console.log('Verified the minimum-exponent 27 exclusion.');
