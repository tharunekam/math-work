import assert from "node:assert/strict";

const finiteOffsets = [[],[0],[0,1],[0,1,2],[0,1],[0,1],[0,1,4],[0,1,2],[0,1,4],[0,1,3],[0,1,3],[0,2,5],[0,4,6,7],[0,1,3,9],[0,1,4,10],[0,1,3,8],[0,1,4,10],[0,1,5,16],[0,1,4,10],[0,1,4,10],[0,1,4,10],[0,1,3,8,12],[0,1,3,8,12],[0,1,3,8,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12,17],[0,1,4,10,12,17],[0,1,4,10,12,17],[0,1,4,10,12,17]];
const offsets = [0, 1, 4, 10, 12, 17];
const triangle = n => n * (n - 1) / 2;

// At most budget vertices are selected. Translation puts one vertex of the
// smaller nonempty side at zero. Choose the largest attainable column degrees.
function maximumLocalEdges(order, shifts, budget) {
  let largest = 0;
  for (let size = 1; size <= Math.min(Math.floor(budget / 2), order); size++) {
    const degrees = new Uint8Array(order);
    function update(row, delta) {
      for (const shift of shifts) degrees[(row + shift) % order] += delta;
    }
    function choose(start, left) {
      if (left === 0) {
        const columns = Array.from(degrees).sort((a, b) => b - a);
        const edges = columns.slice(0, budget - size).reduce((a, b) => a + b, 0);
        largest = Math.max(largest, edges);
        return;
      }
      for (let row = start; row <= order - left; row++) {
        update(row, 1);
        choose(row + 1, left - 1);
        update(row, -1);
      }
    }
    update(0, 1);
    choose(1, size - 1);
  }
  return largest;
}

function attainablePalettes() {
  const differences = new Set(offsets.flatMap(a => offsets.filter(b => a !== b).map(b => a - b)));
  assert.equal(differences.size, 30);
  assert.ok([...differences].every(difference => Math.abs(difference) <= 17));
  for (let order = 1; order <= 34; order++) {
    const shifts = finiteOffsets[order];
    assert.equal(new Set(shifts).size, shifts.length);
    assert.ok(shifts.every(offset => Number.isInteger(offset) && offset >= 0 && offset < order));
    if (order >= 31) assert.equal(shifts.length, 6);
    assert.ok(maximumLocalEdges(order, shifts, 9) <= 11);
  }
  const attained = new Set();
  for (let n = 0; n <= 159; n++) {
    const order = Math.floor(n / 4);
    const degree = (finiteOffsets[order] ?? offsets).length;
    for (let edges = 0; edges <= order * degree; edges++) {
      attained.add(triangle(n) - 2 * edges);
    }
  }
  return attained;
}

// Each non-tail color has a least prefix containing it. For a shared role
// the first edge or attachment supplies that prefix. Every later occurrence
// is checked to contain it. Private colors occur once. A three-dimensional
// prefix sum therefore counts literal colors on every class-prefix subset.
function verifyGraph(targets, total, a, b, d, encoded) {
  const n = a + b + d;
  assert.ok(n > 0 && n <= 2 * total && encoded >= 0 && encoded < 3 ** 9);
  const forbidden = new Uint8Array(total + 1);
  for (const target of targets) {
    assert.ok(Number.isInteger(target) && target > 0 && target < total);
    forbidden[target] = 1;
  }
  const modes = Array.from({length: 9}, (_, role) => Math.floor(encoded / 3 ** role) % 3);
  const roleColors = new Uint32Array(9);
  const minimumX = new Uint32Array(9);
  const minimumY = new Uint32Array(9);
  const minimumZ = new Uint32Array(9);
  const zLength = d + 1;
  const xStride = (b + 1) * zLength;
  const palettes = new Uint32Array((a + 1) * xStride);
  palettes[0] = 1;
  let nextColor = 1;

  function paint(role, x, y, z) {
    if (modes[role] === 0) return;
    if (modes[role] === 1 && roleColors[role] !== 0) {
      assert.ok(minimumX[role] <= x && minimumY[role] <= y && minimumZ[role] <= z);
      return;
    }
    if (modes[role] === 1) {
      roleColors[role] = nextColor;
      minimumX[role] = x;
      minimumY[role] = y;
      minimumZ[role] = z;
    }
    nextColor++;
    palettes[x * xStride + y * zLength + z]++;
  }

  const groupOf = i => i < a ? 0 : i < a + b ? 1 : 2;
  const crossRoles = [[0, 6, 7], [6, 0, 8], [7, 8, 0]];
  for (let j = 0; j < n; j++) {
    const right = groupOf(j);
    const x = right === 0 ? j + 1 : 0;
    const y = right === 1 ? j - a + 1 : 0;
    const z = right === 2 ? j - a - b + 1 : 0;
    paint(2 * right + 1, x, y, z);
    for (let i = 0; i < j; i++) {
      const left = groupOf(i);
      if (left === right) paint(2 * left, x, y, z);
      else if (left === 0) paint(crossRoles[left][right], i + 1, y, z);
      else paint(crossRoles[left][right], x, i - a + 1, z);
    }
  }
  assert.equal(nextColor, total);

  for (let x = 1; x <= a; x++) {
    const start = x * xStride;
    for (let i = 0; i < xStride; i++) palettes[start + i] += palettes[start + i - xStride];
  }
  for (let x = 0; x <= a; x++) {
    for (let y = 1; y <= b; y++) {
      const start = x * xStride + y * zLength;
      for (let z = 0; z <= d; z++) palettes[start + z] += palettes[start + z - zLength];
    }
  }
  for (let x = 0; x <= a; x++) {
    for (let y = 0; y <= b; y++) {
      const start = x * xStride + y * zLength;
      for (let z = 1; z <= d; z++) palettes[start + z] += palettes[start + z - 1];
    }
  }
  for (const count of palettes) assert.equal(forbidden[count], 0);
  assert.equal(palettes.at(-1), total);
  return {patterns: palettes.length, edges: triangle(n), order: n};
}

export { attainablePalettes, maximumLocalEdges, triangle, verifyGraph };
