"use strict";

// Replay the five-column VC obstruction from the two forbidden induced graphs.
// Run with node verification/check_five_columns.js. No external packages.
function pairs(n) {
  const result = [];
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) result.push([a, b]);
  }
  return result;
}

function makeGraph(k, columns, masks, rowEdges) {
  const n = k + masks.length;
  const adjacent = Array.from({length: n}, () => Array(n).fill(false));
  function add(a, b) { adjacent[a][b] = adjacent[b][a] = true; }
  pairs(k).forEach(([a, b], i) => { if (columns & (1 << i)) add(a, b); });
  masks.forEach((mask, i) => {
    for (let j = 0; j < k; j++) if (mask & (1 << j)) add(k + i, j);
  });
  pairs(masks.length).forEach(([a, b], i) => { if (rowEdges & (1 << i)) add(k + a, k + b); });
  return adjacent;
}

function forbidden(A) {
  const edges = pairs(A.length).filter(([a, b]) => A[a][b]);
  for (const [a, b] of edges) {
    for (const [c, d] of edges) {
      if (new Set([a, b, c, d]).size === 4 &&
          !A[a][c] && !A[a][d] && !A[b][c] && !A[b][d]) return "matching";
    }
  }
  for (const [a, b] of edges) {
    for (const [c, d] of edges) {
      if (!(b < c && A[a][c] && A[a][d] && A[b][c] && A[b][d])) continue;
      const clique = [a, b, c, d];
      const groups = new Map();
      for (let v = 0; v < A.length; v++) {
        if (clique.includes(v)) continue;
        const mask = clique.reduce((s, u, i) => s + (Number(A[v][u]) << i), 0);
        if (![3,5,6,9,10,12].includes(mask)) continue;
        for (const w of groups.get(15 ^ mask) || []) if (!A[v][w]) return "split";
        if (!groups.has(mask)) groups.set(mask, []);
        groups.get(mask).push(v);
      }
    }
  }
  return null;
}

function certificate() {
  const columnPairs = pairs(5);
  const report = {column_graphs: 0, assignments: 0, mixed: 0, matching: 0, split: 0};
  for (let layout = 0; layout < 1024; layout++) {
    let masks;
    if (layout === 0) masks = [5,9,6,10]; // 02,03,12,13
    else if (layout === 1023) masks = [3,12,5,10]; // 01,23,02,13
    else {
      const A = makeGraph(5, layout, [], 0);
      const edge = columnPairs.find(([a,b]) => !A[a][b] && columnPairs.some(
        ([c,d]) => c !== a && c !== b && d !== a && d !== b && A[c][d]));
      if (!edge) throw new Error("No disjoint opposite bits: " + layout);
      masks = edge.map(i => 1 << i);
      report.mixed++;
    }
    for (let bits = 0; bits < 2 ** pairs(masks.length).length; bits++) {
      const violation = forbidden(makeGraph(5, layout, masks, bits));
      if (!violation) throw new Error("Unruled configuration: " + [layout, masks, bits]);
      report[violation]++;
      report.assignments++;
    }
    report.column_graphs++;
  }
  const masks = Array.from({length: 8}, (_, i) => i);
  const small = makeGraph(3, 7, masks, 0);
  if (forbidden(small)) throw new Error("The shattered-triple example has a forbidden subgraph");
  const traces = masks.map((_, i) => [0,1,2].reduce((s,j) => s + (Number(small[3+i][j]) << j), 0));
  if (new Set(traces).size !== 8) throw new Error("Missing triple trace");
  const rows = [0, 49152, 41472, 63344, 35336, 52744, 43528, 65280, 32904, 54524, 41640, 61680, 35464, 52428, 43690, 32766];
  const columns = [14,13,11,7];
  const sharp = rows.map(bits => Array.from({length:16}, (_, i) => !!(bits & (1 << i))));
  for (const [i,j] of pairs(16)) if (sharp[i][j] !== sharp[j][i]) throw new Error("Asymmetric graph");
  if (sharp.some((row,i) => row[i]) || forbidden(sharp)) throw new Error("Invalid four-column example");
  const four = sharp.map(row => columns.reduce((s,c,i) => s + (Number(row[c]) << i), 0));
  if (four.some((value,i) => value !== i)) throw new Error("Missing four-column trace");
  return {...report, lower_example: {vertices: small.length, columns: [0,1,2], traces},
          sharp_example: {vertices: 16, edges: pairs(16).filter(([i,j]) => sharp[i][j]).length,
                          columns, row_bits: rows, traces: four}};
}

console.log(JSON.stringify(certificate(), null, 2));
