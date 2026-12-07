import assert from 'node:assert/strict';

// The middle-parameter inequality is multiplied by four fifths here.
// All box centers and half widths have the common integer denominator 2*D.
const D = 32768;
const den = 2 * D;
const directions = [1, -1];
const hinges = [];
for (let i = 0; i < 5; i++) {
  for (const d of directions) {
    const row = Array(5).fill(0);
    row[i] = row[(i + d + 5) % 5] = 2;
    row[(i + 2 * d + 10) % 5] = 1;
    hinges.push(row);
  }
}

function innerProduct(a, b) {
  return a.reduce((sum, x, i) => sum + x * b[i], 0);
}

function determinant(rows) {
  if (rows.length === 1) return rows[0][0];
  return rows[0].reduce((total, x, i) => {
    const minor = rows.slice(1).map(row => row.filter((_, j) => i !== j));
    return total + (i % 2 ? -1 : 1) * x * determinant(minor);
  }, 0);
}

function derivativeNorm() {
  const signs = Array.from({length: 5}, (_, i) =>
    Array.from({length: 5}, (_, j) => +(i === j)));
  const rows = [...signs, ...hinges];
  let nondegenerate = 0;
  let equalityRays = 0;
  function enumerate(active, first) {
    if (active.length === 4) {
      const ray = Array.from({length: 5}, (_, j) => {
        const minor = active.map(row => row.filter((_, k) => k !== j));
        return (j % 2 ? -1 : 1) * determinant(minor);
      });
      const norm = ray.reduce((sum, x) => sum + Math.abs(x), 0);
      if (!norm) return;
      nondegenerate++;
      const total = hinges.reduce((sum, row) => sum + Math.abs(innerProduct(row, ray)), 0);
      assert(4 * total >= 5 * norm);
      if (4 * total === 5 * norm) equalityRays++;
      return;
    }
    for (let j = first; j < rows.length; j++) enumerate([...active, rows[j]], j + 1);
  }
  enumerate([], 0);
  assert(equalityRays > 0);
  return {nondegenerate, equalityRays, exactMinimumRatio: '5/8'};
}

function inspectBoxes(requiredDenominator) {
  const counts = {visits: 0, uniform: 0, template: 0, interval: 0, maxDepth: 0};
  function divide(lo, hi, depth) {
    counts.visits++;
    counts.maxDepth = Math.max(depth, counts.maxDepth);
    if (lo.every(x => 20 * x >= 7 * D) && hi.every(x => 20 * x <= 9 * D)) {
      counts.uniform++;
      return;
    }
    for (let i = 0; i < 5; i++) {
      const inside = lo.every((x, j) =>
        (j === i || j === (i + 1) % 5) ? 8 * x >= 7 * D : 8 * hi[j] <= D);
      if (inside) {
        counts.template++;
        return;
      }
    }
    const center = lo.map((x, i) => x + hi[i]);
    const radius = lo.map((x, i) => hi[i] - x);
    const energy = center.reduce((sum, x, i) => sum + x * center[(i + 2) % 5], 0);
    let value = 15 * energy - 12 * den * den;
    const gradient = center.map((_, i) => 15 * (center[(i + 2) % 5] + center[(i + 3) % 5]));
    for (const row of hinges) {
      const hinge = 2 * den - innerProduct(row, center);
      if (hinge > 0) {
        value += 2 * hinge * den;
        row.forEach((x, i) => { gradient[i] -= 2 * den * x; });
      }
    }
    const loss = gradient.reduce((sum, x, i) =>
      sum + Math.abs(x) * radius[i] + 15 * radius[i] * radius[(i + 2) % 5], 0);
    const lower = requiredDenominator * (value - loss);
    assert(Number.isSafeInteger(lower));
    if (lower >= den * den) {
      counts.interval++;
      return;
    }
    const width = Math.max(...radius);
    assert(width >= 2);
    const axis = radius.indexOf(width);
    const cut = (lo[axis] + hi[axis]) / 2;
    assert(Number.isInteger(cut));
    const firstHi = [...hi];
    const secondLo = [...lo];
    firstHi[axis] = secondLo[axis] = cut;
    divide(lo, firstHi, depth + 1);
    divide(secondLo, hi, depth + 1);
  }
  divide(Array(5).fill(0), Array(5).fill(D), 0);
  assert(counts.visits === 2 * (counts.uniform + counts.template + counts.interval) - 1);
  return counts;
}

const report = {
  qRange: ['6249/12500', '6251/12500'],
  uRange: ['1249/2500', '1251/2500'],
  outsideMidpointGap: '1/40',
  derivative: derivativeNorm(),
  subdivision: inspectBoxes(40),
  regularComplement: {gap: '1/12', subdivision: inspectBoxes(12)}
};
console.log(JSON.stringify(report, null, 2));
