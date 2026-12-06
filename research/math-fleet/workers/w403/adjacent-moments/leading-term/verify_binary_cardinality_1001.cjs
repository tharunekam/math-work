'use strict';

const assert = require('node:assert/strict');
const {leading} = require('./fixed_cardinality_301.cjs');
const {independentLeading} = require('./independent_cardinality_leading.cjs');
const {replayLargePair} = require('./large_order_prefix.cjs');
const saved = require('./binary-cardinality-1001.json');

function verifyCase(parameters,facts,replayLargePair) {
  const [ordinary, exceptional, minimum, difference] = parameters;
  const q = exceptional + 2;
  let left = facts[ordinary] << BigInt(Math.max(0,difference+1));
  let right = facts[q] << BigInt(Math.max(0,-difference-1));
  let a = left, b = right;
  while (b) [a,b] = [b,a%b];
  left /= a;
  right /= a;
  const heads = {[ordinary]:[left,left],[q]:[right,right]};
  for (const height of [130,550,1400,3500]) {
    const result = replayLargePair(ordinary,q,Math.log2(minimum),heads,height);
    if (result.remaining === 0) return [...parameters,height,result.nodes,
      result.stages.at(-1)[0],result.maxWidth];
  }
  throw Error('Unfinished case ' + JSON.stringify(parameters));
}

const maximum = 1001;
const first = leading(maximum);
assert.deepEqual(independentLeading(maximum), first);
const factorials = [1n];
for (let i = 1; i <= maximum + 2; ++i) {
  factorials.push(factorials[i-1] * BigInt(i));
}
const rows = first.cases.map(p => verifyCase(p, factorials, replayLargePair));
assert.deepEqual(rows,saved.rows);
assert.equal(first.eligible,saved.eligible_cardinality_pairs);
assert.equal(new Set(rows.map(r=>r.slice(0,2).join(','))).size,saved.surviving_cardinality_pairs);
assert.equal(rows.length,saved.cases);
assert.equal(rows.reduce((a,r)=>a+r[5],0),saved.prefix_nodes);
assert.equal(Math.max(...rows.map(r=>r[6])),saved.largest_exponent_examined);
assert.equal(Math.max(...rows.map(r=>r[7])),saved.largest_frontier);
console.log('Verified', rows.length, 'cases and', saved.prefix_nodes, 'binary prefixes.');
