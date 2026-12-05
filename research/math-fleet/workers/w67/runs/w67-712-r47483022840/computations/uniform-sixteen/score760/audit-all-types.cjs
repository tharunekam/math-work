'use strict';

const fs = require('node:fs');
const path = require('node:path');

function factorials(n) {
  const result = [1n];
  for (let i = 1; i <= n; ++i) result.push(result[i - 1] * BigInt(i));
  return result;
}

function populationCounts(n) {
  const result = new Uint8Array(1 << n);
  for (let mask = 1; mask < result.length; ++mask) {
    result[mask] = 1 + result[mask & (mask - 1)];
  }
  return result;
}

// A vertex is encoded by the set of the six triples that contain it.
function edgeRelabellings() {
  const relabellings = [];
  function visit(order, used) {
    if (order.length === 6) {
      relabellings.push(Array.from({length: 64}, (_, mask) => {
        let renamed = 0;
        for (let i = 0; i < 6; ++i) renamed |= ((mask >> i) & 1) << order[i];
        return renamed;
      }));
      return;
    }
    for (let next = 0; next < 6; ++next) {
      if (!(used & (1 << next))) visit([...order, next], used | (1 << next));
    }
  }
  visit([], 0);
  return relabellings;
}

function inspectOrbits(vertices, permutations, factorial) {
  const multiplicity = new Uint8Array(64);
  for (const word of vertices) ++multiplicity[word];
  const types = [...new Set(vertices)];
  let edgeAutomorphisms = 0;
  let canonical = null;
  for (const rename of permutations) {
    if (types.every(word => multiplicity[word] === multiplicity[rename[word]])) {
      ++edgeAutomorphisms;
    }
    const image = vertices.map(word => rename[word]).sort((a, b) => a - b);
    const key = String.fromCharCode(...image);
    if (canonical === null || key < canonical) canonical = key;
  }
  let automorphisms = BigInt(edgeAutomorphisms);
  for (const word of types) automorphisms *= factorial[multiplicity[word]];
  if (factorial[16] % automorphisms !== 0n) throw Error('Nonintegral orbit size');
  return {canonical, labelled: factorial[16] / automorphisms};
}

function edgesOf(vertices) {
  const edges = Array(6).fill(0);
  for (let vertex = 0; vertex < vertices.length; ++vertex) {
    for (let edge = 0; edge < 6; ++edge) {
      if (vertices[vertex] & (1 << edge)) edges[edge] |= 1 << vertex;
    }
  }
  return edges;
}

function auditShapeCensus(roster) {
  const permutations = edgeRelabellings();
  const factorial = factorials(16);
  const count = populationCounts(16);
  const triples = [], quadruples = [];
  for (let mask = 0; mask < count.length; ++mask) {
    if (count[mask] === 3) triples.push(mask);
    if (count[mask] === 4) quadruples.push(mask);
  }

  const seen = new Set();
  let labelled = 0n, eligible = 0, possible = 0, minimumForced = 16;
  for (const occupied of roster) {
    if (occupied.length > 16 || occupied.some(word =>
        !Number.isInteger(word) || word < 1 || word >= 64)) throw Error('Invalid vertex mask');
    const vertices = occupied.concat(Array(16 - occupied.length).fill(0));
    const edges = edgesOf(vertices);
    if (new Set(edges).size !== 6 || edges.some(edge => count[edge] !== 3)) {
      throw Error('Expected six distinct three-element sets');
    }
    const orbit = inspectOrbits(vertices, permutations, factorial);
    if (seen.has(orbit.canonical)) throw Error('Repeated isomorphism class');
    seen.add(orbit.canonical);
    labelled += orbit.labelled;

    const degrees = vertices.map(word => count[word]).sort((a, b) => b - a);
    if (degrees.slice(0, 8).reduce((a, b) => a + b, 0) < 14) continue;
    const covers = mask => edges.every(edge => (mask & edge) !== 0);
    if (triples.some(covers)) continue;
    ++eligible;
    let forcedHigh = 0;
    for (const mask of quadruples) if (covers(mask)) forcedHigh |= mask;
    minimumForced = Math.min(minimumForced, count[forcedHigh]);
    if (count[forcedHigh] <= 8) ++possible;
  }

  let expected = 1n;
  for (let i = 0; i < 6; ++i) expected = expected * BigInt(560 - i) / BigInt(i + 1);
  if (labelled !== expected || possible !== 0) throw Error('Census or exclusion failed');
  return {unlabelled: seen.size, labelled: String(labelled), expected: String(expected),
    eligible, minimumForced, possible};
}

const roster = JSON.parse(fs.readFileSync(path.join(__dirname, 'all-six-hole-types.json'), 'utf8'));
console.log(JSON.stringify(auditShapeCensus(roster), null, 2));
