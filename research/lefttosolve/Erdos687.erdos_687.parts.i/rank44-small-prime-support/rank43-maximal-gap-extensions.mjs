import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const file = new URL('./rank43-maximal-gap-extensions.json', import.meta.url);
const data = JSON.parse(readFileSync(file, 'utf8'));
const commonWidths = [];

for (const [index, rows] of data.fixed_start_residues.entries()) {
  const expected = data.tests[index];
  assert.equal(rows.length, 43);
  const primes = rows.map(([prime]) => prime);
  assert.equal(new Set(primes).size, 43);
  for (const p of primes) {
    for (let d = 2; d * d <= p; d++) assert.notEqual(p % d, 0);
  }
  for (const p of [2, 5, 61]) assert(primes.includes(p));
  assert.equal(2 * 5 * 61, 610);
  const isUnit = (offset) => rows.every(([p, start]) => (start + offset) % p !== 0);
  const local = [];
  for (let offset = -2; offset <= 612; offset++) if (isUnit(offset)) local.push(offset);
  assert.deepEqual(local, expected.unit_offsets_in_closed_range_minus2_to612);
  const left = [], right = [];
  for (let i = 0; left.length < 29; i--) if (isUnit(i)) left.push(i);
  for (let i = 610; right.length < 29; i++) if (isUnit(i)) right.push(i);
  assert.deepEqual(left, expected.left);
  assert.deepEqual(right, expected.right);
  assert.equal((right[28] - left[28]) / 2, data.half_span);
  const result = [];
  for (let added = 0; added <= 28; added++) {
    const candidates = Array.from({ length: added + 1 }, (_, i) => right[added - i] - left[i]);
    const width = Math.max(...candidates);
    result.push({ added, width, best_left_removals: candidates.flatMap((v, i) => v === width ? [i] : []) });
  }
  assert.deepEqual(result, expected.widths);
  commonWidths.push(result.map(({width}) => width));
}
assert.deepEqual(commonWidths[0], commonWidths[1]);
assert.equal(commonWidths[0][1], data.arbitrary_new_prime_one_step_width);
console.log(JSON.stringify({ orientations: 2, firstWidth: commonWidths[0][0], widths: commonWidths[0] }));
