// Run with node verify_spf.mjs COUNTS.jsonl. No packages are required.
// Enumerate every odd composite by least prime factor. The independent Python
// counter enumerates prime pairs and counts the finitely many exceptions.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const rows = readFileSync(process.argv[2], 'utf8').trim().split('\n').map(JSON.parse);
const limit = Math.max(...rows.map(row => row.limit));
const least = new Uint32Array(limit + 1);
for (let p = 3; p * p <= limit; p += 2) {
  if (least[p]) continue;
  for (let m = p * p; m <= limit; m += 2 * p) {
    if (!least[m]) least[m] = p;
  }
}
const fib = [1, 2];
while (fib.at(-1) < limit) fib.push(fib.at(-1) + fib.at(-2));
const shifts = new Set();
for (const f of fib) {
  for (const g of fib) {
    if (g * g > limit - f) break;
    if (f % 2 || g % 2) shifts.add(f + g * g);
  }
}
const sorted = [0, 1].map(parity =>
  [...shifts].filter(h => h % 2 === parity).sort((a, b) => a - b)
);
function prefixLength(values, last) {
  let lo = 0;
  let hi = values.length;
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (values[mid] <= last) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}
for (const row of rows) {
  const [a, b] = row.c.split('/').map(Number);
  // A composite m <= limit has least factor p <= sqrt(limit).
  assert.ok(Number.isSafeInteger(limit * b * b));
  const observed = [0, 0];
  for (let m = 9; m < row.limit; m += 2) {
    const p = least[m];
    if (!p) continue;
    const maxShift = Math.min(row.limit, Math.floor(p * p * b * b / (a * a))) - m;
    if (maxShift < 2) continue;
    observed[0] += prefixLength(sorted[1], maxShift);
    observed[1] += prefixLength(sorted[0], maxShift);
  }
  assert.deepEqual(observed, row.incidences);
  console.log(JSON.stringify({limit: row.limit, c: row.c, verified: observed}));
}
