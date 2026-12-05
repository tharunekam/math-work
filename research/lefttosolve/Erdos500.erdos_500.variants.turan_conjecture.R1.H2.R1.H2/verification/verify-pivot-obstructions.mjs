#!/usr/bin/env node
// Finite consistency check for W390LinkVC.clean_avoidsMatching and clean_avoidsSplit.
// Run: node verify-pivot-obstructions.mjs > pivot-obstructions.json
// No imports, randomness, or input files. The output is deterministic JSON.
//
// A host is a simple undirected 3-uniform hypergraph on vertices 0,...,n-1.
// Clean means every four-set induces 0, 2, or 3 edges. For a pivot p the link
// joins distinct x,y when {p,x,y} is a host edge; the pivot remains isolated.
// The forbidden split graph is K4 with two nonadjacent peripheral vertices
// whose neighborhoods in the K4 are disjoint two-sets. Its ordered definition
// forces distinct vertices: each clique vertex has three neighbors in the K4,
// each peripheral has two, and the two peripheral neighborhoods differ.
// The two adjacent pairs and zero cross edges similarly force four different
// vertices in an induced matching.

function combinations(n, k) {
  const result = [];
  function visit(prefix, first) {
    if (prefix.length === k) {
      result.push(prefix);
      return;
    }
    for (let next = first; next < n; next++) visit([...prefix, next], next + 1);
  }
  visit([], 0);
  return result;
}

function permutations(vertices) {
  if (vertices.length === 0) return [[]];
  return vertices.flatMap((vertex, index) =>
    permutations(vertices.filter((_, j) => j !== index)).map(rest => [vertex, ...rest]));
}

function vertexMask(vertices) {
  return vertices.reduce((mask, vertex) => mask | (1 << vertex), 0);
}

function weight(mask) {
  let count = 0;
  while (mask !== 0) {
    mask &= mask - 1;
    count++;
  }
  return count;
}

function forbiddenFaceCount(count) {
  return count === 1 || count === 4;
}

function edgeSubmask(face, edges) {
  return edges.reduce((mask, edge, index) =>
    (face & edge) === edge ? mask | (1 << index) : mask, 0);
}

function indexMasks(vertices) {
  return new Map(vertices.map((v, index) => [vertexMask(v), index]));
}

function relabel(mask, edgeImages) {
  let image = 0;
  for (let index = 0; index < edgeImages.length; index++) {
    if ((mask >>> index) & 1) image |= edgeImages[index];
  }
  return image;
}

function cleanSixClasses(triples) {
  const tripleIndex = indexMasks(triples);
  const faces = combinations(6, 4).map(face => edgeSubmask(vertexMask(face), triples.map(vertexMask)));
  const relabelings = permutations([0, 1, 2, 3, 4, 5]).map(permutation =>
    triples.map(edge => 1 << tripleIndex.get(vertexMask(edge.map(v => permutation[v])))));
  const classified = new Uint8Array(1 << triples.length);
  const classes = [];
  let labeled = 0;
  for (let host = 0; host < classified.length; host++) {
    if (faces.some(face => forbiddenFaceCount(weight(face & host)))) continue;
    labeled++;
    if (classified[host]) continue;
    const orbit = new Set(relabelings.map(images => relabel(host, images)));
    for (const image of orbit) classified[image] = 1;
    classes.push({representative: host, size: orbit.size});
  }
  if (classes.reduce((sum, item) => sum + item.size, 0) !== labeled) {
    throw new Error("Six-vertex orbit sizes do not cover the labeled clean hosts.");
  }
  return {classes, labeled, examined: classified.length};
}

// Counts induced matchings by four-set, and split witnesses by clique four-set
// and unordered peripheral pair. Both are equivalent to their ordered existence tests.
function countObstructions(neighbors, fours) {
  let matching = 0;
  let split = 0;
  for (const vertices of fours) {
    const clique = vertexMask(vertices);
    const degrees = vertices.map(v => weight(neighbors[v] & clique));
    if (degrees.every(d => d === 1)) matching++;
    if (!degrees.every(d => d === 3)) continue;
    for (let x = 0; x < neighbors.length; x++) {
      if ((clique >>> x) & 1) continue;
      const nx = neighbors[x] & clique;
      if (weight(nx) !== 2) continue;
      for (let y = 0; y < x; y++) {
        if (((clique | neighbors[x]) >>> y) & 1) continue;
        const ny = neighbors[y] & clique;
        if (weight(ny) === 2 && (nx & ny) === 0) split++;
      }
    }
  }
  return {matching, split};
}

function addEdge(neighbors, x, y) {
  neighbors[x] |= 1 << y;
  neighbors[y] |= 1 << x;
}

function positiveControls() {
  const matching = new Uint32Array(4);
  addEdge(matching, 0, 1);
  addEdge(matching, 2, 3);
  const oneMatching = countObstructions(matching, combinations(4, 4));
  const split = new Uint32Array(6);
  for (const [x, y] of combinations(4, 2)) addEdge(split, x, y);
  for (const [x, y] of [[4, 0], [4, 1], [5, 2], [5, 3]]) addEdge(split, x, y);
  const oneSplit = countObstructions(split, combinations(6, 4));
  if (oneMatching.matching !== 1 || oneSplit.split !== 1) {
    throw new Error("A positive-control graph failed its obstruction test.");
  }
  return {matching_graph: oneMatching, split_graph: oneSplit};
}

function run() {
  const controls = positiveControls();
  const sixTriples = combinations(6, 3);
  const sixPairs = combinations(6, 2);
  const six = cleanSixClasses(sixTriples);
  const tripleIndex = indexMasks(sixTriples);
  const pairIndex = indexMasks(sixPairs);
  const oldFaces = sixTriples.map(t => edgeSubmask(vertexMask(t), sixPairs.map(vertexMask)));
  const sevenTriples = combinations(7, 3);
  const sevenTriplesIndex = indexMasks(sevenTriples);
  const sevenFours = combinations(7, 4);
  // For a fixed pivot cache each possible link edge and its host triple index.
  const pivotEdges = Array.from({length: 7}, (_, p) =>
    combinations(7, 2).filter(t => !t.includes(p)).map(([x, y]) =>
      [x, y, sevenTriplesIndex.get(vertexMask([p, x, y]))]));
  const edgeSources = sevenTriples.map(t => t[2] === 6
    ? {added: true, index: pairIndex.get(vertexMask(t.slice(0, 2)))}
    : {added: false, index: tripleIndex.get(vertexMask(t))});
  const linkChoices = 1 << sixPairs.length;
  let cleanExtensions = 0;
  let labeledSeven = 0;
  let pivots = 0;
  let matching = 0;
  let split = 0;
  for (const {representative: base, size: orbitSize} of six.classes) {
    for (let newLink = 0; newLink < linkChoices; newLink++) {
      // Old four-sets were checked on the base. A new four-set has one old
      // potential edge and three potential link edges through vertex 6.
      if (oldFaces.some((face, i) =>
        forbiddenFaceCount(weight(newLink & face) + ((base >>> i) & 1)))) continue;
      cleanExtensions++;
      labeledSeven += orbitSize;
      const present = edgeSources.map(({added, index}) => ((added ? newLink : base) >>> index) & 1);
      for (const link of pivotEdges) {
        const neighbors = new Uint32Array(7);
        for (const [x, y, index] of link) {
          if (present[index]) addEdge(neighbors, x, y);
        }
        const counts = countObstructions(neighbors, sevenFours);
        matching += counts.matching;
        split += counts.split;
        pivots++;
      }
    }
  }
  if (matching || split) throw new Error("A clean pivot link contained a forbidden obstruction.");
  return {
    schema: 1,
    scope: "Exhaustive on seven vertices up to relabeling of the first six vertices. A finite cross-check of two link lemmas.",
    clean_four_edge_counts: [0, 2, 3],
    labeling: "Triples and pairs in lexicographic increasing order. Bit i encodes the i-th tuple. Vertex 6 is the distinguished extension vertex.",
    multiplicity: "An extension of each six-vertex orbit representative is counted once per link mask. Orbit-size weights recover the labeled seven-vertex count with vertex 6 fixed.",
    lean_declarations: ["W390LinkVC.clean_avoidsMatching", "W390LinkVC.clean_avoidsSplit"],
    positive_controls: controls,
    six_labeled_examined: six.examined,
    six_labeled_clean: six.labeled,
    six_clean_isomorphism_classes: six.classes.length,
    extensions_per_representative: linkChoices,
    extensions_examined: six.classes.length * linkChoices,
    clean_representative_extensions: cleanExtensions,
    seven_labeled_clean: labeledSeven,
    representative_extension_pivot_graphs: pivots,
    induced_matching_occurrences: matching,
    induced_split_occurrences: split
  };
}

console.log(JSON.stringify(run(), null, 2));
