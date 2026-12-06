import assert from "node:assert/strict";

const norm = (u, v) => Math.max(Math.abs(u), Math.abs(v), Math.abs(u + v));
const ball = [];
const relations = [];
for (let u = -4; u <= 4; u++) {
  for (let v = -4; v <= 4; v++) {
    if (norm(u, v) <= 2) ball.push([u, v]);
    if (norm(u, v) > 0 && norm(u, v) <= 4) relations.push([u, v]);
  }
}
assert.equal(ball.length, 19);
assert.equal(relations.length, 60);
assert.ok(relations.every(([u, v]) => Math.abs(u + 5 * v) >= 1 && Math.abs(u + 5 * v) <= 20));

function coordinates(index, moduli) {
  const result = [];
  for (const modulus of moduli) {
    result.push(index % modulus);
    index = Math.floor(index / modulus);
  }
  return result;
}

function translate(point, offset, sign, moduli) {
  let index = 0;
  let stride = 1;
  for (let i = 0; i < moduli.length; i++) {
    index += stride * ((point[i] + sign * offset[i] + moduli[i]) % moduli[i]);
    stride *= moduli[i];
  }
  return index;
}

// A cycle through the left origin is equivalent to two internally disjoint
// simple half-paths to the same midpoint. Translation moves any left vertex
// to the origin, so trying this one starting vertex suffices.
function hasCycle(adjacency, halfLength) {
  const byMidpoint = Array.from({length: adjacency.length}, () => []);
  const path = [0];
  function visit(vertex) {
    if (path.length === halfLength + 1) {
      const interior = path.slice(1, -1);
      const previous = byMidpoint[vertex];
      if (previous.some(other => interior.every(point => !other.includes(point)))) return true;
      previous.push(interior);
      return false;
    }
    for (const next of adjacency[vertex]) {
      if (path.includes(next)) continue;
      path.push(next);
      if (visit(next)) return true;
      path.pop();
    }
    return false;
  }
  return visit(0);
}

function auditGroup(moduli) {
  const size = moduli.reduce((product, modulus) => product * modulus, 1);
  const points = Array.from({length: size}, (_, i) => coordinates(i, moduli));
  let pairs = 0;
  let good = 0;
  const goodPairs = [];
  for (let a = 1; a < size; a++) {
    for (let b = a + 1; b < size; b++) {
      const offsets = [points[0], points[a], points[b]];
      const adjacency = Array.from({length: 2 * size}, (_, vertex) => {
        const left = vertex < size;
        return offsets.map(offset => (left ? size : 0) +
          translate(points[vertex % size], offset, left ? 1 : -1, moduli));
      });
      const actual = !hasCycle(adjacency, 2) && !hasCycle(adjacency, 4);
      // Distinct images of the radius-two ball give the arithmetic test.
      const images = new Set(ball.map(([u, v]) => moduli.map((modulus, i) => {
        const residue = (u * points[a][i] + v * points[b][i]) % modulus;
        return (residue + modulus) % modulus;
      }).join(",")));
      assert.equal(actual, images.size === 19);
      if (actual) {
        good++;
        goodPairs.push([a, b]);
      }
      pairs++;
    }
  }
  if (moduli.length === 1) {
    if (size < 19 || size === 20) assert.equal(good, 0);
    if (size === 19) {
      assert.equal(good, 18);
      assert.ok(goodPairs.every(([a, b]) => [8, 12].some(ratio => a * ratio % 19 === b)));
    }
    if (size >= 21) assert.ok(goodPairs.some(([a, b]) => a === 1 && b === 5));
  }
  if (size === 20) assert.equal(good, 0);
  return {moduli, pairs, good};
}

const groups = [
  ...Array.from({length: 38}, (_, i) => [i + 3]),
  [2,2], [2,3], [2,4], [2,5], [2,6], [3,3], [3,4], [3,5], [4,4],
  [2,10], [2,2,5], [2,2,2], [3,3,3], [5,5], [4,6], [6,6],
];
const results = groups.map(auditGroup);
const pairs = results.reduce((sum, row) => sum + row.pairs, 0);
assert.equal(pairs, 12096);
console.log(JSON.stringify({groups: groups.length, pairs, results}, null, 2));
