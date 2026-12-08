'use strict';
const assert = require('node:assert/strict');
const vertices = Array.from({length: 17}, (_, i) => i);
const residues = new Set([1, 2, 4, 8, 9, 13, 15, 16]);
const adjacency = vertices.map(i => vertices.reduce(
  (row, j) => row | (Number(residues.has((j-i+17)%17)) << j), 0));

function combinations(items, size) {
  if (!size) return [[]];
  return items.flatMap((x, i) => combinations(items.slice(i+1), size-1).map(xs => [x, ...xs]));
}

function binaryKernel(rows) {
  const reduced = rows.slice(), pivots = [];
  for (const col of vertices) {
    const height = pivots.length;
    const pivot = reduced.findIndex((row, i) => i >= height && ((row >> col) & 1));
    if (pivot < 0) continue;
    [reduced[height], reduced[pivot]] = [reduced[pivot], reduced[height]];
    for (let i = 0; i < reduced.length; i++) {
      if (i !== height && ((reduced[i] >> col) & 1)) reduced[i] ^= reduced[height];
    }
    pivots.push(col);
  }
  return vertices.filter(col => !pivots.includes(col)).map(free =>
    pivots.reduce((v, col, i) => v | (((reduced[i] >> free) & 1) << col), 1 << free));
}

function nonsingular(rows) {
  const m = rows.slice();
  for (let col = 0; col < m.length; col++) {
    const pivot = m.findIndex((v, i) => i >= col && ((v >> col) & 1));
    if (pivot < 0) return false;
    [m[col], m[pivot]] = [m[pivot], m[col]];
    for (let i = col + 1; i < m.length; i++) {
      if ((m[i] >> col) & 1) m[i] ^= m[col];
    }
  }
  return true;
}

function rankOfBitVectors(vectors) {
  const basis = new Map();
  for (let v of vectors) {
    while (v) {
      const firstBit = v & -v;
      const old = basis.get(firstBit);
      if (old === undefined) {
        basis.set(firstBit, v);
        break;
      }
      v ^= old;
    }
  }
  return basis.size;
}

function wedgeSquareRow(sites, columns, basis) {
  const wedge = columns.map(cols => nonsingular(sites.map(i => cols.reduce(
    (v, j, k) => v | (((basis[j] >> i) & 1) << k), 0))));
  let coordinate = 0, vector = 0n;
  for (let i = 0; i < wedge.length; i++) {
    for (let j = i; j < wedge.length; j++, coordinate++) {
      if (wedge[i] && wedge[j]) vector |= 1n << BigInt(coordinate);
    }
  }
  return vector;
}

const pairs = [[], [0], [0,1], [0,3]];
const triples = [[0,1,2], [0,1,3], [0,1,4], [0,1,6], [0,1,7], [0,3,6]];
const tables = [];
for (const root of [0,1]) {
  for (const unitSupport of (root ? pairs : pairs.concat(triples))) {
    const rows = adjacency.map((v,i) => v ^ ((root ^ Number(unitSupport.includes(i))) << i));
    let basis = binaryKernel(rows);
    const atoms = vertices.filter(i => !unitSupport.includes(i));
    if (root === 0) {
      atoms.push(17);
      basis = basis.map(v => v | ((v.toString(2).replaceAll('0','').length % 2) << 17));
    }
    const kernelCoordinates = basis.map((_,i) => i);
    for (let degree = 1; degree <= (root ? 3 : 4) - unitSupport.length; degree++) {
      const coordinates = combinations(kernelCoordinates,degree);
      const vectors = combinations(atoms,degree).map(sites => wedgeSquareRow(sites,coordinates,basis));
      const rank = rankOfBitVectors(vectors);
      assert.equal(rank,vectors.length);
      tables.push({root,unitSupport,degree,columns:vectors.length,rank});
    }
  }
}
assert.equal(tables.length,24);
assert.ok(tables.some(row => row.columns === 3060));
console.log(JSON.stringify({rankOneDirection:'17 coordinate atoms, plus the constant atom at the even dyadic root',tables},null,2));
