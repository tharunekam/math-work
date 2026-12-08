import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const core = JSON.parse(readFileSync(new URL('four-large-prime-family.json', import.meta.url), 'utf8'));
const large = process.argv.length > 2 ? process.argv.slice(2).map(Number) : [307, 311, 313, 317];
assert.equal(large.length, 4);
assert.equal(new Set(large).size, 4);
for (const p of large) {
  assert(Number.isSafeInteger(p) && p >= 307);
  for (let d = 2; d <= p / d; ++d) assert.notEqual(p % d, 0);
}

function mod(a, p) { return (a % p + p) % p; }
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
function inverse(a, p) {
  let b = p, x = 1n, y = 0n;
  while (b) {
    const q = a / b;
    [a, b] = [b, a - q * b];
    [x, y] = [y, x - q * y];
  }
  assert.equal(a, 1n);
  return mod(x, p);
}
function permutations(a) {
  if (!a.length) return [[]];
  return a.flatMap((x, i) => permutations(a.filter((_, j) => i !== j)).map(t => [x, ...t]));
}
function crt(rows) {
  let x = 0n, m = 1n;
  for (const [p, a] of rows.map(([p, a]) => [BigInt(p), BigInt(a)])) {
    x += m * mod((a - x) * inverse(m % p, p), p);
    m *= p;
  }
  return x;
}

const rows = core.ordinary_rows.slice(0, 40);
const D = rows.reduce((m, [p]) => m * BigInt(p), 1n);
const N = large.reduce((m, p) => m * BigInt(p), D);
const representative = rows.map(([p, a]) => [p, (p - a) % p]);
const oriented = permutations(core.half_remaining).map(h =>
  crt(representative.concat(large.map((p, i) => [p, -2 * h[i]]))));
const mirror = oriented.map(x => mod(-616n - x, N));
const starts = [...oriented, ...mirror];
const target = new Set(starts);
assert.equal(target.size, 48);
assert.equal(gcd(oriented[0] - mirror[0], D), 6n);

const frequencies = new Map();
for (const x of starts) for (const y of starts) {
  const d = mod(x - y, N);
  frequencies.set(d, (frequencies.get(d) ?? 0) + 1);
  if (x !== y) assert(!target.has(mod(x + x - y, N)));
}
const histogram = {};
let energy = 0;
for (const m of frequencies.values()) {
  histogram[m] = (histogram[m] ?? 0) + 1;
  energy += m * m;
}
assert.deepEqual(histogram, {1: 48, 2: 888, 4: 108, 48: 1});
assert.equal(energy, 7632);

// Extend oriented cubes by increasing direction. Canonical vertex sets remove root and basis choices.
const levels = Array.from({length: 5}, () => new Set());
function extend(vertices, directions, next) {
  levels[directions.length].add(vertices.map(String).sort().join(','));
  if (next >= starts.length) return;
  const x = vertices[0];
  for (let i = next; i < starts.length; i++) {
    const u = mod(starts[i] - x, N);
    if (!u) continue;
    const lifted = vertices.map(y => mod(y + u, N));
    if (!lifted.every(y => target.has(y))) continue;
    const combined = [...vertices, ...lifted];
    assert.equal(new Set(combined).size, combined.length);
    extend(combined, [...directions, u], i + 1);
  }
}
for (const x of starts) extend([x], [], 0);
const cubeCounts = levels.map(s => s.size);
assert.deepEqual(cubeCounts, [48, 1128, 384, 18, 0]);
console.log(JSON.stringify({large, histogram, energy, cubeCounts}));
