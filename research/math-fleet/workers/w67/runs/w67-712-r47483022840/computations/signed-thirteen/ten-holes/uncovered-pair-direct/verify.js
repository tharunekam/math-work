// The missing link pairs are ordinary simple graphs on the eight core points.
// At least 13 missing pairs is handled by the analytic tetrahedron count.
const SIZE = 8;
const MAX_MISSING = 12;
function popcount(mask) {
  let count = 0;
  while (mask) {
    mask &= mask - 1;
    count++;
  }
  return count;
}
function pairIndex(a, b) {
  if (a > b) return pairIndex(b, a);
  return b * (b - 1) / 2 + a;
}
function adjacency(n, code) {
  const graph = Array(n).fill(0);
  for (let b = 1; b < n; b++) {
    for (let a = 0; a < b; a++) {
      if ((code >>> pairIndex(a,b)) & 1) {
        graph[a] |= 1 << b;
        graph[b] |= 1 << a;
      }
    }
  }
  return graph;
}
function canonicalCode(graph) {
  function refine(partition) {
    for (;;) {
      const next = [];
      for (const block of partition) {
        const groups = new Map();
        for (const vertex of block) {
          const counts = partition.map(cell =>
            cell.reduce((sum,v) => sum + ((graph[vertex] >>> v) & 1),0)
          ).join(",");
          if (!groups.has(counts)) groups.set(counts,[]);
          groups.get(counts).push(vertex);
        }
        for (const counts of [...groups.keys()].sort()) next.push(groups.get(counts));
      }
      if (next.length === partition.length) return next;
      partition = next;
    }
  }
  function individualize(partition) {
    const cells = refine(partition);
    const i = cells.findIndex(cell => cell.length > 1);
    if (i < 0) {
      const order = cells.flat();
      let code = 0;
      for (let b = 1; b < order.length; b++)
        for (let a = 0; a < b; a++)
          if ((graph[order[a]] >>> order[b]) & 1) code |= 1 << pairIndex(a,b);
      return code;
    }
    const tested = [];
    let best = Infinity;
    for (const v of cells[i]) {
      // A transposition of twins is an automorphism of this colored graph.
      if (tested.some(w => ((graph[v] ^ graph[w]) & ~(1 << v | 1 << w)) === 0)) continue;
      tested.push(v);
      const rest = cells[i].filter(w => w !== v);
      const child = [...cells.slice(0,i),[v],rest,...cells.slice(i+1)];
      best = Math.min(best,individualize(child));
    }
    return best;
  }
  return individualize([graph.map((_,i) => i)]);
}
function representatives() {
  let codes = [0];
  for (let n = 2; n <= SIZE; n++) {
    const next = new Set();
    for (const code of codes) {
      const graph = adjacency(n-1,code);
      for (let neighbors = 0; neighbors < 1 << (n-1); neighbors++) {
        if (popcount(code) + popcount(neighbors) > MAX_MISSING) continue;
        const child = graph.map((row,i) => row | (((neighbors >>> i) & 1) << (n-1)));
        child.push(neighbors);
        next.add(canonicalCode(child));
      }
    }
    codes = [...next].sort((a,b) => a-b);
  }
  return codes;
}
function tetrahedronHitting(codes) {
  const triples = [], tripleId = new Map(), fours = [];
  for (let a = 0; a < SIZE; a++)
    for (let b = 0; b < a; b++)
      for (let c = 0; c < b; c++) {
        tripleId.set(1 << a | 1 << b | 1 << c,triples.length);
        triples.push([a,b,c]);
      }
  for (let mask = 0; mask < 1 << SIZE; mask++) {
    if (popcount(mask) !== 4) continue;
    const faces = [];
    for (let v = 0; v < SIZE; v++)
      if ((mask >>> v) & 1) faces.push(tripleId.get(mask ^ (1 << v)));
    fours.push(faces);
  }
  let nodes = 0, packingPrunes = 0;
  function canHit(clauses,budget) {
    nodes++;
    if (budget < 0) return false;
    if (clauses.length === 0) return true;
    const frequency = Array(triples.length).fill(0);
    for (const row of clauses) for (const face of row) frequency[face]++;
    const weight = row => row.reduce((sum,t) => sum+frequency[t],0);
    const ordered = clauses.slice().sort((a,b) => weight(a)-weight(b));
    const used = new Set();
    let disjoint = 0;
    for (const row of ordered) {
      if (row.some(t => used.has(t))) continue;
      if (++disjoint > budget) {
        packingPrunes++;
        return false;
      }
      for (const face of row) used.add(face);
    }
    const branch = ordered[0].slice().sort((a,b) => frequency[b]-frequency[a]);
    return branch.some(t => canHit(clauses.filter(row => !row.includes(t)),budget-1));
  }
  const records = [];
  for (const code of codes) {
    const graph = adjacency(SIZE,code);
    const m = popcount(code);
    const allowed = triples.map(([a,b,c]) =>
      Boolean((graph[a] & (1 << b | 1 << c)) || (graph[b] & (1 << c)))
    );
    const potential = allowed.filter(Boolean).length;
    const tetrahedra = fours.filter(row => row.every(t => allowed[t]));
    const before = nodes;
    const possible = canHit(tetrahedra,potential - (17 + 2*m));
    if (possible) throw Error("Counterexample for missing-pair graph " + code);
    records.push([code,m,potential,tetrahedra.length,nodes-before,0]);
  }
  return {nodes,packingPrunes,records};
}
function checkLowerExample(witness) {
  const edges = new Set(witness);
  if (edges.size !== 72 || witness.length !== 72) throw Error("wrong edge count");
  for (const t of edges) {
    if (t < 0 || t >= 1024 || popcount(t) !== 3 || (t & 768) === 768)
      throw Error("invalid edge or covered pair");
  }
  for (let q = 0; q < 1024; q++) {
    if (popcount(q) !== 4) continue;
    const vertices = Array.from({length:10},(_,v) => v).filter(v => (q >>> v) & 1);
    if (vertices.every(v => edges.has(q ^ (1 << v)))) throw Error("tetrahedron");
  }
  return true;
}
// Flood each isomorphism orbit using the seven adjacent transpositions of the labels.
// The bitmap independently tests disjointness and total coverage at every edge count.
function checkOrbitCoverage(records) {
  const actions = [];
  for (let v = 0; v < 7; v++) {
    const swap = i => i === v ? v+1 : i === v+1 ? v : i;
    const tables = [];
    for (let block = 0; block < 4; block++) {
      const table = new Uint32Array(128);
      for (let b = 1; b < 8; b++) for (let a = 0; a < b; a++) {
        const k = pairIndex(a,b);
        if (Math.floor(k/7) !== block) continue;
        const bit = 1 << (k % 7), image = 1 << pairIndex(swap(a),swap(b));
        for (let x = 0; x < 128; x++) if (x & bit) table[x] |= image;
      }
      tables.push(table);
    }
    actions.push(tables);
  }
  const visited = new Uint32Array(1 << 23);
  const queue = new Uint32Array(40320);
  const totals = Array(13).fill(0), sizes = [];
  for (const [code,m] of records) {
    if (visited[code >>> 5] & (1 << (code & 31))) throw Error("Overlapping orbit " + code);
    visited[code >>> 5] |= 1 << (code & 31);
    queue[0] = code;
    let size = 1;
    for (let i = 0; i < size; i++) {
      const g = queue[i], x0 = g & 127, x1 = (g >>> 7) & 127;
      const x2 = (g >>> 14) & 127, x3 = g >>> 21;
      for (const a of actions) {
        const h = a[0][x0] | a[1][x1] | a[2][x2] | a[3][x3];
        const index = h >>> 5, bit = 1 << (h & 31);
        if (visited[index] & bit) continue;
        if (size === queue.length) throw Error("Orbit exceeds 8!");
        visited[index] |= bit;
        queue[size++] = h;
      }
    }
    totals[m] += size;
    sizes.push(size);
  }
  let expected = 1;
  for (let m = 0; m <= MAX_MISSING; m++) {
    if (totals[m] !== expected) throw Error("Incomplete labelled level " + m);
    expected = expected * (28-m) / (m+1);
  }
  return {totals,sizes,count:totals.reduce((sum,v) => sum+v,0)};
}

const fs = require("node:fs");
const path = require("node:path");
const expected = JSON.parse(fs.readFileSync(path.join(__dirname,"receipt.json"),"utf8"));
const codes = representatives();
const proof = tetrahedronHitting(codes);
const orbits = checkOrbitCoverage(proof.records);
const records = proof.records.map((r,i) => [...r,orbits.sizes[i]].join("\t")).join("\n")+"\n";
if (records !== fs.readFileSync(path.join(__dirname,"records.tsv"),"utf8"))
  throw Error("The per-case transcript has changed.");
if (proof.nodes !== expected.hitting_search_nodes || proof.packingPrunes !== expected.disjoint_packing_prunes ||
    orbits.count !== expected.labelled_graphs || codes.length !== expected.classes)
  throw Error("Receipt mismatch");
checkLowerExample(expected.witness.ordinary);
console.log(JSON.stringify({classes:codes.length,labelled:orbits.count,nodes:proof.nodes,
  disjointPackingPrunes:proof.packingPrunes,upper:72,attained:72}));
