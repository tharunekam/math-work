import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {outsideDecision} from './outside-decision.mjs';

const ledger = JSON.parse(readFileSync(new URL('./outside28-complete.json', import.meta.url)));
const W = new Set(ledger.witness);
assert.equal(W.size, 40);
for (const a of W) {
  assert.ok(Number.isInteger(a) && a >= 1 && a <= 90 && W.has(91-a));
  for (let d = 1; a+3*d <= 90; d++) {
    assert.ok(!(W.has(a+d) && W.has(a+2*d) && W.has(a+3*d)));
  }
}
assert.equal(ledger.partition.length, 15);
for (let mask = 0; mask < 64; mask++) {
  const matches = ledger.partition.filter(r => (mask & ((1 << r.pinN)-1)) === r.pin);
  assert.equal(matches.length, 1);
}
for (const row of ledger.partition) {
  assert.ok([3,6].includes(row.pinN) && row.pin >= 0 && row.pin < 2**row.pinN);
  assert.equal(row.q, 28);
  assert.deepEqual(row.found, []);
}
for (const key of ['nodes','leaves','crossCalls']) {
  assert.equal(ledger.partition.reduce((sum,r) => sum+r[key], 0), ledger.totals[key]);
}
const only = process.argv[2] === undefined ? null : Number(process.argv[2]);
assert.ok(only === null || (Number.isInteger(only) && only >= 0 && only < 15));
for (const [i,row] of ledger.partition.entries()) {
  if (only !== null && i !== only) continue;
  assert.deepEqual(outsideDecision(ledger.witness,row.q,row.pinN,row.pin),row);
  console.log('Verified partition', i, 'with', row.nodes, 'branching nodes');
}
