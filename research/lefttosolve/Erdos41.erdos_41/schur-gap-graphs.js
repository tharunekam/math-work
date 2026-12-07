"use strict";
const vertices = 6;
const edges = [];
for (let i = 0; i < vertices; ++i)
  for (let j = i + 1; j < vertices; ++j) edges.push([i, j]);
const bit = (i, j) => 1 << edges.findIndex(([a, b]) => a === i && b === j);
const triangles = [];
for (let i = 0; i < vertices; ++i)
  for (let j = i + 1; j < vertices; ++j)
    for (let k = j + 1; k < vertices; ++k)
      triangles.push(bit(i,j) | bit(i,k) | bit(j,k));
const free = mask => triangles.every(t => (t & mask) !== t);
const source = Array.from({length: vertices}, (_, i) => 128n ** BigInt(i));
let graphs = 0, maximal = 0, tripleChecks = 0, pairTests = 0;
for (let mask = 0; mask < 1 << edges.length; ++mask) {
  if (!free(mask)) continue;
  ++graphs;
  const row = [...source];
  for (let k = 0; k < edges.length; ++k) {
    if (!(mask & (1 << k))) continue;
    const [i, j] = edges[k];
    const d = source[j] - source[i];
    const tag = 128n ** BigInt(vertices + k);
    row.push(tag, tag + 3n*d, tag + 11n*d);
  }
  const gaps = new Set();
  for (let i = 0; i < row.length; ++i)
    for (let j = 0; j < i; ++j) gaps.add(row[i] - row[j]);
  for (let k = 0; k < edges.length; ++k) {
    const [i,j] = edges[k], d = source[j] - source[i];
    if ([3n,8n,11n].every(a => gaps.has(a*d)) !== Boolean(mask & (1 << k)))
      throw Error("wrong induced edge");
    ++pairTests;
  }
  if (edges.some((_,k) => !(mask & (1 << k)) && free(mask | (1 << k)))) continue;
  ++maximal;
  const sums = new Set();
  for (let i = 0; i < row.length; ++i)
    for (let j = 0; j <= i; ++j)
      for (let k = 0; k <= j; ++k) {
        const sum = row[i]+row[j]+row[k];
        if (sums.has(sum)) throw Error("nontrivial triple collision");
        sums.add(sum);
        ++tripleChecks;
      }
}
const report = {vertices, graphs, maximal, tripleChecks, pairTests};
console.log(JSON.stringify(report));
