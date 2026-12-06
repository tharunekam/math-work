import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const record = JSON.parse(read('strict-reduction-receipt.json'));
const source = read('../../notes/c00-sharpness/C00PrimitiveGuard.lean');
assert.equal(createHash('sha256').update(source).digest('hex'), record.graphSHA256);
const block = source.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows = [...block.matchAll(/\| (\d+) => (\d+)/g)].map((match, i) => {
  assert.equal(Number(match[1]), i);
  return Number(match[2]);
});
assert.deepEqual(rows, record.graphRows);
const vertices = rows.map((_, i) => i);
const has = (mask, v) => Boolean(mask & (1 << v));
const members = mask => vertices.filter(v => has(mask, v));
const edges = vertices.flatMap(i => vertices.filter(j => i < j && has(rows[i], j)).map(j => [i, j]));
const energy = w => edges.reduce((s, [i, j]) => s + w[i] * w[j], 0);
const mass = (w, set) => members(set).reduce((s, i) => s + w[i], 0);
const independents = [];
for (let mask = 0; mask < 8192; mask++) {
  if (members(mask).every(i => (mask & rows[i]) === 0)) independents.push(mask);
}
const maximal = independents.filter(x => !independents.some(y => y !== x && (x & y) === x));
assert.deepEqual(maximal, record.maximalIndependentMasks);
assert.equal(independents.length, record.allIndependentCount);
const q = record.centerNumerators;
assert.equal(q.reduce((a, b) => a + b), 35);
assert.equal(Math.max(...independents.map(m => mass(q, m))), 12);
assert.deepEqual(maximal.map(m => mass(q, m)), record.maximalIndependentCenterMassNumerators);
assert.deepEqual(maximal.filter(m => mass(q, m) === 12), record.maximumSets);
assert.equal(record.maximumSets.length, 13);
for (const p of record.automorphisms) {
  assert.equal(new Set(p).size, 13);
  assert(p.every((t, i) => q[t] === q[i]));
  for (const i of vertices) for (const j of vertices) {
    assert.equal(has(rows[i], j), has(rows[p[i]], p[j]));
  }
}
for (const [i, j] of edges.filter(([i, j]) => i !== 4 && j !== 4)) {
  const f = v => record.foldToF3[record.foldP4[v]];
  assert([3,4,5].includes((f(i) + 8 - f(j)) % 8));
}
const witness = Array(13).fill(0);
for (const [orbit, value] of [[ [0,3,11,12], 5 ], [ [1,2,7,10], 9 ], [ [4], 24 ], [ [5,6,8,9], 5 ]]) {
  for (const v of orbit) witness[v] = value;
}
assert.equal(witness.reduce((a, b) => a + b), 100);
assert(record.coreOrbit.every(mask => mass(witness, mask) === 52));
assert.equal(Math.max(...maximal.map(mask => mass(witness, mask))), 39);
assert.equal(energy(witness), 1704);
assert.equal(2500 / 50 - 49, 1);
console.log(JSON.stringify({edges:edges.length, independent:independents.length, maximal:maximal.length,
  centerIndependence:'12/35', centerAttainers:record.maximumSets.length,
  foldsChecked:edges.filter(e => !e.includes(4)).length, automorphisms:record.automorphisms.length,
  heavyWitness:{coreMass:'52/100', independence:'39/100', unorderedEnergy:'1704/10000'},
  crownUnorderedBound:'49/2500', crownUnorderedSaving:'1/2500'}, null, 2));
