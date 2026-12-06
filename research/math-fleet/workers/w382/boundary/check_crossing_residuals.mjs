/** Recheck every residual pair directly in the 90 physical coordinates. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const read = name => readFileSync(new URL(name, import.meta.url));
const record = JSON.parse(read('crossing-residuals.json'));
const raw = read('crossing-residuals21.tsv');
assert.equal(createHash('sha256').update(raw).digest('hex'), record.unordered21_witnesses_sha256);
const cover = record.equal_population.greedy_cover;
function occupied(left, right, index) {
  const word = index < 45 ? left : right;
  const bit = index < 45 ? index : 89 - index;
  return Math.floor(word / 2**bit) % 2 === 1;
}
function hits(l,r,a,d) {
  return Number.isInteger(a) && Number.isInteger(d) && a >= 0 && d > 0
    && a+d < 45 && a+2*d >= 45 && a+3*d < 90
    && [0,1,2,3].every(k => occupied(l,r,a+k*d));
}
function half(word, size) {
  assert(Number.isSafeInteger(word) && word >= 0 && word < 2**45);
  const bits = BigInt(word);
  assert.equal(bits.toString(2).split('1').length-1, size);
  for (let d = 1n; 3n*d < 45n; d++) {
    assert.equal(bits & (bits>>d) & (bits>>(2n*d)) & (bits>>(3n*d)), 0n);
  }
}
let previous, diagonal = 0, count = 0;
const assigned = Array(cover.length).fill(0);
for (const line of raw.toString('ascii').trim().split('\n')) {
  const [l,r,code] = line.split(' ').map(Number);
  half(l,21); half(r,21);
  assert(l <= r && (!previous || previous[0] < l || (previous[0] === l && previous[1] < r)));
  assert(hits(l,r,code%90,Math.floor(code/90)));
  const i = cover.findIndex(([a,d]) => hits(l,r,a,d));
  assert(i >= 0);
  assigned[i]++;
  previous = [l,r];
  if (l === r) diagonal++;
  count++;
}
assert.deepEqual(assigned,cover.map(row=>row[2]));
assert.equal(count,record.equal_population.unordered_rejected);
assert.equal(2*count-diagonal,record.equal_population.both);
for (const [l,r,a,d] of record.asymmetric_witnesses) {
  half(l,22); half(r,21);
  assert(hits(l,r,a,d));
}
console.log(JSON.stringify({unordered_21:count,diagonal,oriented_21:2*count-diagonal,
  cover_progressions:cover.length,oriented_22_21:record.asymmetric_witnesses.length}));
