import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {cutoff, triangular, singleCopyCapacity, missingInternalTotals} from "../single-copy/model.mjs";
import {singleCopyGeometry} from "../single-copy/geometry.mjs";
import {homogeneousTwo, homogeneousFixedThird} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

export const targets = [449, 450, 451, 452];

const configurations = [
  {target: 449, shift: 1, excludedInternal: 448},
  {target: 450, shift: 2, excludedInternal: 448},
  {target: 451, shift: 1, excludedInternal: 450},
  {target: 452, shift: 2, excludedInternal: 450},
];

const expectedBounds = [0, 15, 18, 19, 20, 20, 21, 21, 20, 19, 18, 13, 12, 9, 4, 1, 0];
const expectedFinite = [
  {
    "target": 449,
    "shift": 1,
    "excludedInternal": 448,
    "graphs": 1773,
    "phases": [
      1771,
      2
    ],
    "edges": 7220141,
    "palettes": 2219876,
    "maxAnchors": 260,
    "rowsSha256": "2113885cc3cebeaf54e1c6dfd21e55d27ae71d7713dfa888c452e116ff62fb41"
  },
  {
    "target": 450,
    "shift": 2,
    "excludedInternal": 448,
    "graphs": 1773,
    "phases": [
      1773,
      0
    ],
    "edges": 7186049,
    "palettes": 2221258,
    "maxAnchors": 266,
    "rowsSha256": "509b8a6aa1520c553d6c53f027ff5c7dd455d5b3a6da3c83a62dde393ad6c5e0"
  },
  {
    "target": 451,
    "shift": 1,
    "excludedInternal": 450,
    "graphs": 1772,
    "phases": [
      1771,
      1
    ],
    "edges": 8072905,
    "palettes": 2167446,
    "maxAnchors": 269,
    "rowsSha256": "2a118acb2514deec7b844731dc1a602300364673cc9fb073963970fbc02f4ec0"
  },
  {
    "target": 452,
    "shift": 2,
    "excludedInternal": 450,
    "graphs": 1772,
    "phases": [
      1765,
      7
    ],
    "edges": 8709118,
    "palettes": 2051148,
    "maxAnchors": 270,
    "rowsSha256": "e2d0b97119e061f0e236f3e68d2a3f586ecdf1977ef83fc04d2eead8862e7767"
  }
];
const expectedRowsSha256 = "0838e9144d55fac0f009c591fade040c742292c9cbd8e7324f8ecd11c849e5c3";

function digest(value) {
  return createHash("sha256").update(JSON.stringify(value)).digest("hex");
}

// This is an upper-bound relaxation: a layer with h endpoints has at most
// floor(h^2/4) cells, and every cell uses one of the selected labels.
// The exceptional-layer counts encode the proved one-copy geometry.
export function endpointBound(labels, budget) {
  const limit = labels === 5 ? 2 : labels === 4 || labels === 6 ? 1 : 0;
  const table = Array.from({length: budget + 1}, () => Array(limit + 1).fill(-1));
  table[0][0] = 0;
  let largest = 0;

  for (let used = 0; used <= budget; used++) {
    for (let count = 0; count <= limit; count++) {
      const previous = table[used][count];
      if (previous < 0) continue;
      largest = Math.max(largest, previous);

      for (let endpoints = 2; used + endpoints <= budget; endpoints++) {
        const capacity = Math.min(labels, Math.floor(endpoints * endpoints / 4));
        for (let cells = 1; cells <= capacity; cells++) {
          const exceptional =
            (labels === 4 && cells === 4 && endpoints === 4) ||
            (labels === 5 && cells === endpoints) ||
            (labels === 6 && cells === 6 && endpoints === 5);
          const nextCount = count + Number(exceptional);
          if (nextCount > limit) continue;
          const next = table[used + endpoints];
          next[nextCount] = Math.max(next[nextCount], previous + cells);
        }
      }
    }
  }
  return largest;
}

export function generate449452() {
  const missing = missingInternalTotals();
  assert.equal(missing.length, 1866);
  assert.equal(missing.at(-1), 7505);

  return configurations.map(configuration => {
    const {target, shift, excludedInternal} = configuration;
    const totals = missing.filter(internal => internal > excludedInternal)
      .map(internal => internal + shift);
    const two = homogeneousTwo(target, totals, 256);
    const singleton = homogeneousFixedThird(target, two.remaining, 1, 256);
    assert.deepEqual(singleton.remaining, []);
    const rows = [...two.rows, ...singleton.rows].sort((a, b) => a[1] - b[1]);
    return {
      ...configuration,
      totals,
      rows,
      phases: [two.rows.length, singleton.rows.length],
    };
  });
}

export function verify449452() {
  const geometry = [5, 7].map(singleCopyGeometry);
  const cellBounds = Array.from({length: 17}, (_, labels) =>
    endpointBound(labels, 32 - 2 * labels));
  assert.deepEqual(cellBounds, expectedBounds);
  assert.equal(Math.max(...cellBounds), 21);

  const excludedInternal = Array.from({length: 9}, (_, i) => 436 + 2 * i);
  for (const forbidden of excludedInternal) {
    for (let order = 0; order <= 31; order++) {
      for (let cells = 0; 2 * cells <= triangular(order); cells++) {
        assert.notEqual(triangular(order) - 2 * cells, forbidden);
      }
    }
    assert.ok(forbidden < triangular(32) - 2 * Math.max(...cellBounds));
  }

  assert.equal(cutoff, triangular(127));
  assert.equal(singleCopyCapacity(128), 191);
  assert.ok(2 * singleCopyCapacity(128) >= 3 * 128 - 6);
  let minimumLargeExcess = Infinity;
  for (let order = 129; order <= 257; order++) {
    const excess = 2 * singleCopyCapacity(order) - 3 * order;
    assert.ok(excess >= 0);
    minimumLargeExcess = Math.min(minimumLargeExcess, excess);
  }
  assert.equal(minimumLargeExcess, 3);

  const finite = [];
  const allRows = [];
  for (const job of generate449452()) {
    const required = new Set(job.totals);
    let edges = 0;
    let palettes = 0;
    let maxAnchors = 0;

    for (const [target, total, a, b, d, code] of job.rows) {
      assert.equal(target, job.target);
      assert.ok(total > target);
      assert.ok(required.delete(total));
      const checked = verifyGraph([target], total, a, b, d, code);
      edges += checked.edges;
      palettes += checked.patterns;
      maxAnchors = Math.max(maxAnchors, checked.order);
    }

    assert.equal(required.size, 0);
    finite.push({
      target: job.target,
      shift: job.shift,
      excludedInternal: job.excludedInternal,
      graphs: job.rows.length,
      phases: job.phases,
      edges,
      palettes,
      maxAnchors,
      rowsSha256: digest(job.rows),
    });
    allRows.push(...job.rows);
  }

  assert.deepEqual(finite, expectedFinite);
  assert.equal(digest(allRows), expectedRowsSha256);
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    targets,
    excludedInternal,
    geometry,
    cellBounds,
    capacity: {
      cutoff,
      firstOrder: 128,
      firstCells: 191,
      componentBand: [129, 257],
      minimumLargeExcess,
    },
    finite,
    requiredPairs: allRows.length,
    literalEdges: finite.reduce((sum, row) => sum + row.edges, 0),
    prefixPalettes: finite.reduce((sum, row) => sum + row.palettes, 0),
    maxAnchors: Math.max(...finite.map(row => row.maxAnchors)),
    rowsSha256: digest(allRows),
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verify449452(), null, 2));
}
