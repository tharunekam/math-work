import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { congruenceDiagonal, cofactorDiagonalWindow, verifyWindowArithmetic } from './cubic-replay.mjs';
const receipt = JSON.parse(readFileSync(new URL('./cubic-ranges.json', import.meta.url), 'utf8'));
assert.deepEqual(verifyWindowArithmetic(), { cases:5200, positive:2224, nonunit:681, impossible:2360 });
const args = process.argv.slice(2).map(Number);
if (args.length && (args.length !== 2 || !args.every(Number.isSafeInteger) || args[0] < 2 || args[0] > args[1] || args[1] > receipt.horizon)) throw Error('Expected inclusive prime bounds in [2,40000]');
const ranges = args.length ? [{ lo:args[0], hi:args[1] }] : receipt.rows;
for (const row of ranges) {
  const d = congruenceDiagonal(5, receipt.horizon, 32, row.lo, row.hi);
  const c = cofactorDiagonalWindow(5, row.lo, row.hi, receipt.horizon);
  assert.deepEqual(d.fixed, c.fixed);
  const result = { lo:row.lo, hi:row.hi, decimalStates:d.states, decimalCandidates:d.candidates, cofactorStates:c.states, cofactorCandidates:c.congruences, fixed:d.fixed };
  if (!args.length) assert.deepEqual(result, row);
  console.log(JSON.stringify(result));
}
