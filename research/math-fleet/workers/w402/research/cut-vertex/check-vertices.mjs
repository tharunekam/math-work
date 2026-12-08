// Exhaust every labelled simple graph through order 7. The witnesses returned
// below are checked by recomputing all degrees in the indicated induced graph.
const pop = mask => {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
};

function* vertices(mask) {
  while (mask) {
    const bit = mask & -mask;
    yield 31 - Math.clz32(bit);
    mask ^= bit;
  }
}

function components(rows, mask) {
  const result = [];
  while (mask) {
    let frontier = mask & -mask;
    let component = frontier;
    while (frontier) {
      let next = 0;
      for (const vertex of vertices(frontier)) next |= rows[vertex];
      frontier = next & mask & ~component;
      component |= frontier;
    }
    result.push(component);
    mask &= ~component;
  }
  return result;
}

function admissible(rows, mask) {
  const degrees = Array.from(vertices(mask), v => pop(rows[v] & mask));
  return degrees.length >= 3 && degrees.every(d => d >= 2)
    && degrees.filter(d => d === 2).length <= 2;
}

function verifySide(rows, cut, wing) {
  const contacts = rows[cut] & wing;
  let mode;
  let retained;
  if (pop(contacts) >= 2) {
    mode = "multi";
    retained = wing | (1 << cut);
  } else {
    if (pop(contacts) !== 1) throw Error("missing contact in connected graph");
    const [port] = vertices(contacts);
    if (pop(rows[port]) >= 3) {
      mode = "high";
      retained = wing;
    } else {
      mode = "low";
      retained = wing & ~(1 << port);
    }
  }
  if (retained === (1 << rows.length) - 1 || !admissible(rows, retained)) {
    throw Error("invalid smaller induced graph");
  }
  return {mode, retained};
}

function checkGraph(rows, counts, witnesses) {
  const all = (1 << rows.length) - 1;
  if (counts) counts.tested++;
  if (!admissible(rows, all)) return;
  if (counts) counts.admissible++;
  const connected = components(rows, all);
  if (connected.length > 1) {
    if (counts) counts.disconnected++;
    for (const side of connected) {
      if (!admissible(rows, side)) throw Error("component lost a degree");
    }
    return;
  }
  if (counts) counts.connected++;
  let hasCut = false;
  for (const cut of vertices(all)) {
    const sides = components(rows, all & ~(1 << cut));
    if (sides.length <= 1) continue;
    hasCut = true;
    if (counts) counts.separatedVertexChoices++;
    let eligible = 0;
    for (const wing of sides) {
      const oldLow = [...vertices(wing)].filter(v => pop(rows[v]) === 2);
      if (oldLow.length > 1) continue;
      eligible++;
      if (counts) counts.eligibleSides++;
      const {mode, retained} = verifySide(rows, cut, wing);
      if (counts) counts.cases[mode]++;
      witnesses[mode] ??= {n: rows.length, rows: [...rows], cut, wing, retained};
    }
    if (eligible === 0) throw Error("all components contained two exceptions");
  }
  if (counts && hasCut) counts.cutGraphs++;
}

export function auditCutVertices() {
  const counts = {tested: 0, admissible: 0, disconnected: 0, connected: 0,
    cutGraphs: 0, separatedVertexChoices: 0, eligibleSides: 0,
    cases: {multi: 0, high: 0, low: 0}, fixtures: {}};
  for (let n = 3; n <= 7; n++) {
    const rows = Array(n).fill(0);
    const edges = [];
    for (let b = 1; b < n; b++) {
      for (let a = 0; a < b; a++) edges.push([a,b]);
    }
    let previous = 0;
    for (let code = 0; code < 2 ** edges.length; code++) {
      const gray = code ^ (code >>> 1);
      if (code > 0) {
        const edgeIndex = 31 - Math.clz32(gray ^ previous);
        const [a,b] = edges[edgeIndex];
        rows[a] ^= 1 << b;
        rows[b] ^= 1 << a;
      }
      previous = gray;
      checkGraph(rows, counts, counts.fixtures);
    }
  }
  // Two disjoint four-cliques connected by a bridge or a length-two path.
  // The latter exercises the low-port case, absent through seven vertices.
  for (const n of [8,9]) {
    const rows = Array(n).fill(0);
    function edge(u,v) {
      rows[u] |= 1 << v;
      rows[v] |= 1 << u;
    }
    for (const start of [0,n-4]) {
      for (let a = 0; a < 4; a++) {
        for (let b = 0; b < a; b++) edge(start+a,start+b);
      }
    }
    edge(3,4);
    if (n === 9) edge(4,5);
    checkGraph(rows, null, counts.fixtures);
  }
  return counts;
}

import {readFileSync} from 'node:fs';
const actual = auditCutVertices();
const expected = JSON.parse(readFileSync(new URL('./small-graphs.json',import.meta.url),'utf8'));
if (JSON.stringify(actual)!==JSON.stringify(expected.counted_graphs)) throw Error('cut vertex enumeration changed');
console.log(JSON.stringify(actual,null,2));
