"use strict";

// Reproduce the two finite checks used in the seven-vertex weight proof.
// Run with node check_seven_vertex_orbits.js.

const vertices = [0, 1, 2, 3, 4, 5];
const weight = [4, -1, 10, -3];

function subsets(items, size) {
  if (size === 0) return [[]];
  return items.flatMap((first, i) =>
    subsets(items.slice(i + 1), size - 1).map(rest => [first, ...rest]));
}

function permutations(items) {
  if (items.length === 0) return [[]];
  return items.flatMap((first, i) =>
    permutations(items.filter((_, j) => j !== i)).map(rest => [first, ...rest]));
}

function containedMask(set, faces) {
  return faces.reduce((mask, face, index) =>
    face.every(vertex => set.includes(vertex)) ? mask | (1 << index) : mask, 0);
}

const pairs = subsets(vertices, 2);
const triples = subsets(vertices, 3);
const quartetFaces = subsets(vertices, 4).map(quartet => containedMask(quartet, triples));
const linkPairs = triples.map(triple => containedMask(triple, pairs));
const fullMask = (1 << triples.length) - 1;
const linkLimit = 1 << pairs.length;
const popcount = new Uint8Array(fullMask + 1);
for (let mask = 1; mask <= fullMask; mask++) {
  popcount[mask] = popcount[mask >>> 1] + (mask & 1);
}

function sixWeight(complement) {
  const original = fullMask ^ complement;
  let total = 0;
  for (const faces of quartetFaces) {
    const edges = popcount[original & faces];
    if (edges === 4) return null;
    total += weight[edges];
  }
  return total;
}

const tripleIndex = new Map(triples.map((triple, i) => [triple.join(","), i]));
const relabelings = permutations(vertices).map(permutation => triples.map(triple => {
  const image = triple.map(vertex => permutation[vertex]).sort((a, b) => a - b);
  return 1 << tripleIndex.get(image.join(","));
}));

function orbitOf(mask) {
  const orbit = new Set();
  for (const relabel of relabelings) {
    let image = 0;
    for (let i = 0; i < triples.length; i++) {
      if (mask & (1 << i)) image |= relabel[i];
    }
    orbit.add(image);
  }
  return orbit;
}

function extensionWeight(complement, link, baseWeight) {
  let total = baseWeight;
  for (let i = 0; i < triples.length; i++) {
    const baseFace = 1 - ((complement >>> i) & 1);
    const edges = baseFace + popcount[link & linkPairs[i]];
    if (edges === 4) return null;
    total += weight[edges];
  }
  return total;
}

function validateSevenCertificate() {
  const negative = new Set();
  let tetrahedronFreeSix = 0;
  for (let mask = 0; mask <= fullMask; mask++) {
    const value = sixWeight(mask);
    if (value === null) continue;
    tetrahedronFreeSix++;
    if (value < 0) negative.add(mask);
  }

  const negativeLabeled = negative.size;
  const orbits = [];
  while (negative.size > 0) {
    const orbit = orbitOf(negative.values().next().value);
    for (const mask of orbit) {
      if (!negative.delete(mask)) throw Error("Negative masks are not closed under relabeling");
    }
    const root = Math.min(...orbit);
    const six = sixWeight(root);
    let eligible = 0;
    let minimum = Infinity;
    let attaining = 0;
    for (let link = 0; link < linkLimit; link++) {
      const score = extensionWeight(root, link, six);
      if (score === null) continue;
      if (score < 0) throw Error(`Negative seven-vertex extension at base ${root}, link ${link}`);
      eligible++;
      if (score < minimum) {
        minimum = score;
        attaining = 1;
      } else if (score === minimum) {
        attaining++;
      }
    }
    orbits.push({root, size: orbit.size, six, eligible, minimum, attaining});
  }
  orbits.sort((a, b) => a.root - b.root);
  const roots = orbits.map(orbit => orbit.root);
  if (roots.join(",") !== "76983,76985,77021,77135,78593") {
    throw Error("The computed exceptional masks differ from the Lean certificate");
  }
  return {
    complementMasks: fullMask + 1,
    tetrahedronFreeSix,
    negativeLabeled,
    linksTried: orbits.length * linkLimit,
    orbits
  };
}

console.log(JSON.stringify(validateSevenCertificate(), null, 2));
