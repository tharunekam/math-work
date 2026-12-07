'use strict';

const assert = require('node:assert/strict');
const { models } = require('./pasch-cone-fillings.cjs');

function pairs(points) {
  const result = [];
  for (let i = 0; i < points.length; i++) {
    for (let j = 0; j < i; j++) result.push([points[j], points[i]]);
  }
  return result;
}

function auditPlane(model) {
  let largestIndependentSet = 0;
  let ninePointMaximum = 0;
  const twelvePointLineCounts = new Set();
  let sevenSections = 0;
  const sevenMasks = new Set();

  for (let mask = 0; mask < (1 << 13); mask++) {
    const points = [];
    for (let i = 0; i < 13; i++) if (mask & (1 << i)) points.push(i);
    const lines = model.lines.filter(line => line.every(i => mask & (1 << i)));
    if (lines.length === 0) largestIndependentSet = Math.max(largestIndependentSet, points.length);
    if (points.length === 9) ninePointMaximum = Math.max(ninePointMaximum, lines.length);
    if (points.length === 12) twelvePointLineCounts.add(lines.length);
    if (points.length !== 7 || lines.length !== 5) continue;

    const degree = new Map(points.map(i => [i, lines.filter(line => line.includes(i)).length]));
    if (!lines.every(line => line.reduce((sum, i) => sum + degree.get(i), 0) === 7)) continue;
    sevenMasks.add(mask);
    sevenSections++;
    const center = points.find(i => degree.get(i) === 1);
    assert.notEqual(center, undefined);
    const adjacent = (i, j) => i !== j && !(mask & (1 << model.op[i][j]));
    const neighbors = points.filter(j => adjacent(center, j));
    assert.equal(neighbors.length, 4);
    assert.ok(neighbors.every(i => neighbors.filter(j => adjacent(i, j)).length === 1));
    assert.equal(pairs(neighbors).filter(([i, j]) => !adjacent(i, j)).length, 4);

    for (const x of points.filter(i => i !== center)) {
      const local = points.filter(y => adjacent(x, y));
      assert.ok(pairs(local).every(([i, j]) => adjacent(i, j)));
    }
  }
  assert.equal(largestIndependentSet, 6);
  assert.equal(ninePointMaximum, 8);
  assert.deepEqual([...twelvePointLineCounts], [20]);

  const reconstructed = new Set();
  for (const pasch of model.pasches) {
    const points = [...new Set(pasch.flat())];
    for (const [a, b] of pairs(points)) {
      const mate = model.op[a][b];
      if (points.includes(mate)) continue;
      reconstructed.add([...points, mate].reduce((mask, i) => mask | (1 << i), 0));
    }
  }
  assert.deepEqual(reconstructed, sevenMasks);
  return { largestIndependentSet, ninePointMaximum, twelvePointLineCounts: [...twelvePointLineCounts], sevenSections };
}

function verify() {
  const planes = models.map(auditPlane);
  assert.deepEqual(planes.map(p => p.sevenSections).sort((a, b) => a - b), [24, 39]);
  const k = 10;
  const n = 3 * k;
  const choose2 = x => x * (x - 1) / 2;
  const choose3 = x => x * (x - 1) * (x - 2) / 6;
  const polynomialSum = 6 * (choose3(n) + 12 * k * k) - 4 * 13 * choose2(n) + 2 * 143 * n;
  const multiplierBound = (polynomialSum - 72 * 225) / 12;
  assert.equal(polynomialSum, 17520);
  assert.equal(multiplierBound, 110);
  assert.equal(3 * multiplierBound / 5, 66);
  return { planes, polynomialSum, multiplierBound, largestNetOrder: 8 };
}

if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
module.exports = { verify };
