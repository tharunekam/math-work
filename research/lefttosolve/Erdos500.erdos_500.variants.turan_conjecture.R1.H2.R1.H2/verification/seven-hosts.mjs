#!/usr/bin/env node
// Enumerate tetrahedron-free 3-graphs on seven labelled vertices. Run with Node.js.
// Add --table to print the complete (e,b,P) multiplicity table.
import {createHash} from "node:crypto";

function subsets(n, k) {
  const sets = [];
  function visit(s, first) {
    if (s.length === k) {
      sets.push(s);
      return;
    }
    for (let i = first; i < n; i++) visit([...s, i], i + 1);
  }
  visit([], 0);
  return sets;
}

const pairs = subsets(6, 2);
const triples = subsets(6, 3);
const quartets = subsets(6, 4);
function faceIndices(outer, inner) {
  return inner.flatMap((face, i) => face.every(v => outer.includes(v)) ? [i] : []);
}
const faceRows = quartets.map(q => faceIndices(q, triples));
const linkRows = triples.map(t => faceIndices(t, pairs));
const limit = 2 ** 20;
const linkLimit = 2 ** 15;
const full = limit - 1;
const pop = new Uint8Array(limit);
for (let x = 1; x < limit; x++) pop[x] = pop[x >>> 1] + (x & 1);

function orbitRepresentatives() {
  const transforms = [];
  const tripleKeys = triples.map(s => s.reduce((mask, i) => mask | (1 << i), 0));
  function permutations(order, remaining) {
    if (remaining.length === 0) {
      transforms.push(triples.map(s => {
        const code = s.reduce((mask, i) => mask | (1 << order[i]), 0);
        return 1 << tripleKeys.indexOf(code);
      }));
      return;
    }
    for (const i of remaining) permutations([...order, i], remaining.filter(j => j !== i));
  }
  permutations([], [0, 1, 2, 3, 4, 5]);
  const visited = new Uint8Array(limit);
  const representatives = [];
  let classes = 0;
  let total = 0;
  for (let h = 0; h < limit; h++) {
    if (visited[h]) continue;
    const positions = triples.flatMap((_, i) => (h >> i) & 1 ? [i] : []);
    let size = 0;
    for (const map of transforms) {
      const image = positions.reduce((m, i) => m | map[i], 0);
      if (visited[image]) continue;
      visited[image] = 1;
      size++;
    }
    total += size;
    classes++;
    const g = full ^ h;
    const counts = faceRows.map(row => row.reduce((sum, i) => sum + ((g >> i) & 1), 0));
    if (counts.includes(4)) continue;
    const b = counts.filter(k => k === 1).length;
    const p = counts.reduce((sum, k) => sum + k * (k - 1) / 2, 0);
    representatives.push({h, g, size, b, p});
  }
  if (classes !== 2136 || total !== limit || representatives.length !== 964) {
    throw Error("Six-vertex orbit census mismatch");
  }
  return representatives;
}

const id = (e, b, p) => (e * 36 + b) * 106 + p;
function census(reps, direct) {
  const type = Array.from({length: 4}, () => new Uint32Array(linkLimit));
  const sizes = new Uint8Array(linkLimit * 20);
  for (let l = 0; l < linkLimit; l++) {
    for (let i = 0; i < triples.length; i++) {
      const size = linkRows[i].reduce((s, j) => s + ((l >> j) & 1), 0);
      sizes[20 * l + i] = size;
      type[size][l] |= 1 << i;
    }
  }
  const rows = new Map();
  for (const base of reps) {
    const oldEdgeCount = pop[base.g];
    for (let l = 0; l < linkLimit; l++) {
      let b = base.b;
      let p = base.p;
      if (direct) {
        // Independently count the four faces of each quartet containing the new vertex.
        let forbidden = false;
        for (let i = 0; i < triples.length; i++) {
          const faces = ((base.g >> i) & 1) + sizes[20 * l + i];
          if (faces === 4) { forbidden = true; break; }
          if (faces === 1) b++;
          p += faces * (faces - 1) / 2;
        }
        if (forbidden) continue;
      } else {
        if (type[3][l] & base.g) continue;
        b += pop[type[0][l] & base.g] + pop[type[1][l] & base.h];
        p += pop[type[2][l]] + 3 * pop[type[3][l]];
        p += pop[type[1][l] & base.g] + 2 * pop[type[2][l] & base.g];
      }
      const e = oldEdgeCount + pop[l];
      const key = id(e, b, p);
      if (!rows.has(key)) rows.set(key, {e, b, p, labeled: 0, extensions: 0, H: base.h, link: l});
      const r = rows.get(key);
      r.labeled += base.size;
      r.extensions++;
    }
  }
  return [...rows.entries()].sort((a, b) => a[0] - b[0]).map(pair => pair[1]);
}

function verify() {
  const reps = orbitRepresentatives();
  const points = census(reps, false);
  const other = census(reps, true);
  const bytes = JSON.stringify(points);
  if (JSON.stringify(other) !== bytes) throw Error("Independent census disagrees");
  const eq = [];
  for (const row of points) {
    const slack = 105 + 25 * row.e - 8 * row.p - 10 * row.b;
    if (slack < 0) throw Error("Negative support slack");
    if (slack === 0) eq.push(row);
  }
  // This feasible equality mixture proves optimality for the specified moment relaxation.
  const mixture = [[15, 16, 40, 11], [19, 10, 60, 2], [23, 0, 85, 14]];
  if (!mixture.every(([e,b,p]) => eq.some(r => r.e === e && r.b === b && r.p === p))) {
    throw Error("A mixture row is missing");
  }
  const mean = [0, 1, 2].map(i => mixture.reduce((s, row) => s + row[3] * row[i], 0));
  if (String(mean) !== "525,196,1750") throw Error("Primal certificate changed");
  const countsByEdges = Array(36).fill(0);
  for (const row of points) countsByEdges[row.e] += row.labeled;
  const negative = reps.map(r => ({
    H: r.h, orbit: r.size,
    weight: faceRows.reduce((s, row) =>
      s + [4,-1,10,-3][row.reduce((k,i) => k + ((r.g >> i) & 1), 0)], 0)
  })).filter(r => r.weight < 0);
  const result = {
    schema: 1, base_classes: reps.length, considered_extensions: reps.length * linkLimit,
    eligible_extensions: points.reduce((s,row) => s + row.extensions, 0),
    labeled_hosts: points.reduce((s,row) => s + row.labeled, 0),
    signatures: points.length, edge_histogram: countsByEdges.map((v,i) => [i,v]).filter(x => x[1]),
    support: "10 b <= 105 + 25 e - 8 P",
    equality: eq, normalized_bound: "c <= 3/10 + (5/2)g - (24/5)g^2",
    upper_at_five_ninths: "28/135", primal_denominator: 27,
    primal_e_b_P_weights: mixture, negative_six_orbits: negative,
    table_sha256: createHash("sha256").update(bytes).digest("hex"),
    scope: "Tetrahedron-free labelled 3-graphs. c = E b / 35, E e = 35 g, E P >= 210 g^2."
  };
  return process.argv.includes("--table") ? points : result;
}
console.log(JSON.stringify(verify(), null, 2));
