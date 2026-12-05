"use strict";

// Exact integer adjacency masks, with bit j indicating adjacency to vertex j.
const cases = [
  {
    "name": "historical_abstract_vc4",
    "rows": [
      0,
      49152,
      41472,
      63344,
      35336,
      52744,
      43528,
      65280,
      32904,
      54524,
      41640,
      61680,
      35464,
      52428,
      43690,
      32766
    ],
    "columns": [
      14,
      13,
      11,
      7
    ],
    "expected": {
      "matching": 0,
      "split": 0,
      "wheel": 12
    }
  },
  {
    "name": "six_pair_rows",
    "rows": [
      190,
      349,
      619,
      903,
      515,
      261,
      134,
      841,
      682,
      412
    ],
    "columns": [
      0,
      1,
      2,
      3
    ],
    "expected": {
      "matching": 0,
      "split": 0,
      "wheel": 0
    }
  },
  {
    "name": "full_vc4_avoiding_three_patterns",
    "rows": [
      19230,
      21805,
      26187,
      30855,
      1025,
      514,
      260,
      1800,
      32451,
      32165,
      31638,
      1801,
      1802,
      1804,
      1807,
      0
    ],
    "columns": [
      0,
      1,
      2,
      3
    ],
    "expected": {
      "matching": 0,
      "split": 0,
      "wheel": 0
    }
  }
];

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function combinations(n, k) {
  const result = [];
  function visit(first, chosen) {
    if (chosen.length === k) {
      result.push(chosen.slice());
      return;
    }
    for (let v = first; v <= n - (k - chosen.length); v++) {
      chosen.push(v);
      visit(v + 1, chosen);
      chosen.pop();
    }
  }
  visit(0, []);
  return result;
}

function auditGraph(rows, columns) {
  const n = rows.length;
  assert(n <= 20, "bit-mask graph exceeds this verifier's documented range");
  assert(rows.every(row => Number.isInteger(row) && row >= 0 && row < 2 ** n),
    "invalid adjacency mask");
  const adjacent = (a, b) => (rows[a] >>> b) & 1;
  for (let a = 0; a < n; a++) {
    assert(!adjacent(a, a), "nonzero diagonal");
    for (let b = 0; b < n; b++) {
      assert(adjacent(a, b) === adjacent(b, a), "asymmetric adjacency");
    }
  }
  assert(new Set(columns).size === columns.length &&
    columns.every(v => Number.isInteger(v) && 0 <= v && v < n), "invalid columns");
  const traceMasks = rows.map((_, a) => columns.reduce(
    (mask, b, position) => mask | (adjacent(a, b) << position), 0));
  const fourSets = combinations(n, 4);
  const sixSets = combinations(n, 6);
  const matchingWitnesses = [];
  const splitWitnesses = [];
  const wheelWitnesses = [];

  // A four-vertex graph with all four degrees equal to one is exactly 2K2.
  for (const clique of fourSets) {
    const degrees = clique.map(a => clique.reduce((sum, b) => sum + adjacent(a, b), 0));
    if (degrees.every(degree => degree === 1)) matchingWitnesses.push(clique);
    if (!degrees.every(degree => degree === 3)) continue;
    const outside = Array.from({length: n}, (_, v) => v).filter(v => !clique.includes(v));
    for (let i = 0; i < outside.length; i++) {
      for (let j = i + 1; j < outside.length; j++) {
        const x = outside[i], y = outside[j];
        if (adjacent(x, y)) continue;
        const nx = clique.filter(v => adjacent(x, v));
        const ny = clique.filter(v => adjacent(y, v));
        if (nx.length === 2 && ny.length === 2 && nx.every(v => !ny.includes(v))) {
          splitWitnesses.push({clique, rows: [x, y], neighborhoods: [nx, ny]});
        }
      }
    }
  }

  // The unique degree-five vertex is the hub. Removing it leaves a simple
  // two-regular graph on five vertices, which is a chordless five-cycle.
  for (const vertices of sixSets) {
    const degrees = vertices.map(a => vertices.reduce((sum, b) => sum + adjacent(a, b), 0));
    if (degrees.filter(degree => degree === 5).length !== 1 ||
        degrees.filter(degree => degree === 3).length !== 5) continue;
    const hub = vertices[degrees.indexOf(5)];
    const rim = vertices.filter(v => v !== hub);
    wheelWitnesses.push({hub, rim});
  }
  const traces = new Set(traceMasks);
  return {
    vertices: n,
    columns,
    traceMasks,
    distinctTraces: traces.size,
    missingTraces: Array.from({length: 2 ** columns.length}, (_, i) => i)
      .filter(mask => !traces.has(mask)),
    fourSubsetsExamined: fourSets.length,
    sixSubsetsExamined: sixSets.length,
    inducedCounts: {
      matching: matchingWitnesses.length,
      split: splitWitnesses.length,
      wheel: wheelWitnesses.length
    },
    witnesses: {matching: matchingWitnesses, split: splitWitnesses, wheel: wheelWitnesses}
  };
}

function graphFromEdges(n, edges) {
  const rows = Array(n).fill(0);
  for (const [a, b] of edges) {
    rows[a] |= 1 << b;
    rows[b] |= 1 << a;
  }
  return rows;
}

function run() {
  const controls = {
    matching: graphFromEdges(4, [[0, 1], [2, 3]]),
    split: graphFromEdges(6, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3],
      [4, 0], [4, 1], [5, 2], [5, 3]]),
    wheel: graphFromEdges(6, [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5],
      [1, 2], [2, 3], [3, 4], [4, 5], [5, 1]])
  };
  const controlCounts = {};
  for (const [name, rows] of Object.entries(controls)) {
    const checked = auditGraph(rows, []);
    assert(checked.inducedCounts[name] === 1, "positive control failed for " + name);
    controlCounts[name] = checked.inducedCounts;
  }
  const results = cases.map(example => {
    const checked = auditGraph(example.rows, example.columns);
    for (const [kind, count] of Object.entries(example.expected)) {
      assert(checked.inducedCounts[kind] === count, example.name + " failed " + kind);
    }
    if (example.name !== "six_pair_rows") {
      assert(checked.distinctTraces === 16 && checked.missingTraces.length === 0,
        example.name + " does not shatter all four columns");
    } else {
      assert([3, 5, 6, 9, 10, 12].every(mask => checked.traceMasks.includes(mask)),
        "a two-element trace is missing");
    }
    return {name: example.name, rows: example.rows, ...checked};
  });
  return {schema: 1, status: "PASS", positiveControls: controlCounts, results};
}

if (typeof module !== "undefined") {
  module.exports = {auditGraph, run};
  if (require.main === module) {
    const fs = require("fs");
    const crypto = require("crypto");
    const result = run();
    const bytes = fs.readFileSync(__filename);
    result.source = {bytes: bytes.length, sha256: crypto.createHash("sha256").update(bytes).digest("hex")};
    process.stdout.write(JSON.stringify(result, null, 2) + "\n");
  }
}
