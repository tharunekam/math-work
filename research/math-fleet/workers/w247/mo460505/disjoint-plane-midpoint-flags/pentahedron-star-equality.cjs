'use strict';

const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const {models} = require('./pasch-cone-fillings.cjs');
const {markedPlaneTables} = require('./seven-direction-star.cjs');
const {sixtyFive, forcedHull, localOptions, addLines} = require('./pentahedron-equality-geometry.cjs');

const types = models.map((m, type) => markedPlaneTables(m).map(A => ({
  type, t: A.t, mark: A.mark < 0 && A.t[4][5] === 6 ? 3 : A.mark
})));
const star = sixtyFive('star'), triangle = sixtyFive('triangle');
const starOptions = types.map((_, i) => localOptions(star, types, i));
const triangleOptions = types.map((_, i) => localOptions(triangle, types, i));
assert.deepEqual(starOptions.map(a => a[0].length), [12, 14]);
assert.deepEqual(triangleOptions.map(a => a[0].length), [96, 544]);
assert.ok(starOptions[0][0].every(a => a.mark >= 0));
assert.ok(triangleOptions[0][0].every(a => a.mark < 0));
const pool = starOptions[0].map((xs, i) => [...xs, ...starOptions[1][i]]);
const cert = JSON.parse(readFileSync(join(__dirname, 'pentahedron-star-equality-witnesses.json'), 'utf8'));
assert.equal(cert.length, 26);
let checked = 0;
for (const [i, row] of cert.entries()) {
  assert.equal(row.seeds.length, 26);
  assert.ok(row.neighbor !== 0 && !star.disjoint(0, row.neighbor));
  for (const [j, w] of row.seeds.entries()) {
    const seed = [Math.floor(w / 4225), Math.floor(w / 65) % 65, w % 65];
    const completed = addLines(star, [...pool[0][i].lines, ...pool[row.neighbor][j].lines]);
    assert.ok(completed);
    const result = forcedHull(completed, seed);
    assert.equal(result.reason, 'foreign');
    assert.ok(result.hull.some(v => !star.planes[result.host].includes(v)));
    ++checked;
  }
}
console.log(JSON.stringify({companionsPerType: [12,14], triangleCompanionsPerType: [96,544],
  verifiedStarContradictions:checked},null,2));
