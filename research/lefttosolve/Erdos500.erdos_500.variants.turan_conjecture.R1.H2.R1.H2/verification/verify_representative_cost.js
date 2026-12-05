/* Verify the exact representative-pullback cost on all n-vertex 3-graphs,
   all set partitions, and all choices of a representative in each class.
   Run with node verify_representative_cost.js. The fixed limit is five vertices.

   In each unordered cell of three distinct labels, write Q for the number
   of triples and E for the number of original edges. The representative
   image is uniform in this cell. Its expected number of edits is
   2 * E * (Q - E) / Q. Every original edge using fewer than three labels
   is removed. The calculation below compares these exact rational costs
   with direct enumeration, using the number of choices as denominator. */

"use strict";

function subsets(n, k) {
  const out = [];
  function visit(start, tuple) {
    if (tuple.length === k) {
      out.push(tuple);
      return;
    }
    for (let x = start; x < n; x++) visit(x + 1, [...tuple, x]);
  }
  visit(0, []);
  return out;
}

function partitions(n) {
  const all = [];
  function visit(x, labels, largest) {
    if (x === n) {
      all.push(labels);
      return;
    }
    // Introduce each new label in order, so every unlabeled partition occurs once.
    for (let y = 0; y <= largest + 1; y++) visit(x + 1, [...labels, y], Math.max(largest, y));
  }
  visit(0, [], -1);
  return all;
}

function countBits(mask) {
  let count = 0;
  while (mask !== 0) {
    mask &= mask - 1;
    count++;
  }
  return count;
}

function tables(n) {
  const triples = subsets(n, 3);
  const quads = subsets(n, 4);
  const index = new Map(triples.map((t, i) => [t.join(","), i]));
  function tripleIndex(x, y, z) {
    if (x === y || y === z || x === z) return -1;
    return index.get([x, y, z].sort((a,b) => a-b).join(","));
  }

  const faceMasks = quads.map(q => triples.reduce((mask, t, i) =>
    mask | (t.every(v => q.includes(v)) ? 1 << i : 0), 0));
  const ordered = [];
  for (let x = 0; x < n; x++) {
    for (let y = 0; y < n; y++) {
      for (let z = 0; z < n; z++) ordered.push(tripleIndex(x,y,z));
    }
  }
  const graphs = Array.from({length: 1 << triples.length}, (_, mask) => {
    const bad = [];
    faceMasks.forEach((faces, q) => {
      const edges = countBits(mask & faces);
      if (edges === 1 || edges === 4) bad.push(q);
    });
    const orderedEdges = ordered.filter(t => t >= 0 && (mask & (1 << t))).length;
    return {bad, orderedEdges, edges: countBits(mask)};
  });
  return {triples, quads, tripleIndex, graphs};
}

function partitionData(n, labels, model) {
  const classCount = n ? 1 + Math.max(...labels) : 0;
  const fibers = Array.from({length: classCount}, (_, i) =>
    Array.from({length: n}, (_, v) => v).filter(v => labels[v] === i));
  const maximum = classCount ? Math.max(...fibers.map(f => f.length)) : 0;
  const minimum = classCount ? Math.min(...fibers.map(f => f.length)) : 1;
  let selections = [[]];
  for (const f of fibers) selections = selections.flatMap(p => f.map(v => [...p,v]));

  let collisionMask = 0;
  const cells = new Map();
  model.triples.forEach((t, i) => {
    const ids = t.map(v => labels[v]).sort((a,b) => a-b);
    if (new Set(ids).size < 3) collisionMask |= 1 << i;
    else {
      const key = ids.join(",");
      cells.set(key, (cells.get(key) || 0) | (1 << i));
    }
  });
  const choices = selections.map(p => ({
    image: model.triples.map(([x,y,z]) => model.tripleIndex(p[labels[x]], p[labels[y]], p[labels[z]])),
    selectedQuads: model.quads.map(q => q.every(x => p.includes(x)))
  }));
  return {maximum, minimum, collisionMask, cells, choices};
}

function verifyOrder(n) {
  const model = tables(n);
  const counts = {n, graphs: model.graphs.length, partitions: 0, hostPartitions: 0,
    pullbacks: 0, cleanPulls: 0, exactMeans: 0, meanBounds: 0, positiveDistinctMeans: 0};
  for (const labels of partitions(n)) {
    const {maximum, minimum, collisionMask, cells, choices} = partitionData(n, labels, model);
    const R = choices.length;
    counts.partitions++;
    for (let G = 0; G < model.graphs.length; G++) {
      const fail = name => { throw Error(name + ": " + JSON.stringify({n, labels, G})); };
      const host = model.graphs[G];
      counts.hostPartitions++;
      let costSum = 0, badChoices = 0;
      for (const {image, selectedQuads} of choices) {
        let H = 0;
        image.forEach((t, i) => {
          if (t >= 0 && (G & (1 << t))) H |= 1 << i;
        });
        const difference = model.graphs[G ^ H];
        if (difference.orderedEdges !== 6 * difference.edges) fail("Ordered discrepancy");
        if (host.bad.some(q => selectedQuads[q])) {
          badChoices++;
        } else {
          if (model.graphs[H].bad.length) fail("Unclean pullback of a clean selection");
          counts.cleanPulls++;
        }
        costSum += difference.edges;
        counts.pullbacks++;
      }
      if (badChoices * minimum ** 4 > R * host.bad.length) fail("Bad-selection probability");

      let exactCost = R * countBits(G & collisionMask), originalMinimum = 0;
      let mixed = false;
      for (const cell of cells.values()) {
        const Q = countBits(cell), E = countBits(G & cell);
        if (R % Q !== 0) fail("Label-cell population does not divide R");
        exactCost += 2 * E * (Q - E) * (R / Q);
        // Each ordering has the same optimum over real table entries: either median bit.
        originalMinimum += 6 * Math.min(E, Q - E);
        if (E > 0 && E < Q) mixed = true;
      }
      if (exactCost !== costSum) fail("Exact cellwise mean");
      if (6 * costSum > R * (2 * originalMinimum + 3 * n * n * maximum)) fail("Mean edit bound");
      counts.positiveDistinctMeans += Number(mixed);
      counts.exactMeans++;
      counts.meanBounds++;
    }
  }
  return counts;
}

function verify() {
  const byOrder = [0, 1, 2, 3, 4, 5].map(verifyOrder);
  const totals = {};
  for (const row of byOrder) {
    for (const [key, value] of Object.entries(row)) {
      if (key !== "n") totals[key] = (totals[key] || 0) + value;
    }
  }
  return {result: "pass", orderLimit: 5, byOrder, totals};
}

if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
module.exports = {verify};
