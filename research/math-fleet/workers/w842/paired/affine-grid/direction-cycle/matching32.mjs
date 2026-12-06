import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {capacityModel} from "./matching347.mjs";
import {homogeneousTwo, homogeneousFixedThird} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

export const targets = [455, 458, 459, 460];

const configurations = [
  {target: 455, shift: 1, excludedInternal: 454},
  {target: 458, shift: 2, excludedInternal: 456},
  {target: 459, shift: 1, excludedInternal: 458},
  {target: 460, shift: 2, excludedInternal: 458},
];

const expectedFinite = [
  {
    "target": 455,
    "shift": 1,
    "excludedInternal": 454,
    "graphs": 4447,
    "phases": [
      4283,
      155,
      9
    ],
    "edges": 69779310,
    "palettes": 22201234,
    "maxAnchors": 336,
    "rowsSha256": "618f9bfa8fc45ee3665cdf45a412ec30e7d5b5150ab5301d7b0e4b994673865f"
  },
  {
    "target": 458,
    "shift": 2,
    "excludedInternal": 456,
    "graphs": 4446,
    "phases": [
      4399,
      45,
      2
    ],
    "edges": 72604269,
    "palettes": 23701427,
    "maxAnchors": 351,
    "rowsSha256": "5f851b48443aa54c0762b81293dda1640d8ca116aae280eef854e9787a8cae34"
  },
  {
    "target": 459,
    "shift": 1,
    "excludedInternal": 458,
    "graphs": 4445,
    "phases": [
      4383,
      59,
      3
    ],
    "edges": 72429034,
    "palettes": 23990563,
    "maxAnchors": 343,
    "rowsSha256": "49fdca63c0df6a09ac373b092b1ba6a1e3058c95254e18d1fa87315311c0e528"
  },
  {
    "target": 460,
    "shift": 2,
    "excludedInternal": 458,
    "graphs": 4445,
    "phases": [
      4355,
      86,
      4
    ],
    "edges": 71771618,
    "palettes": 23928680,
    "maxAnchors": 347,
    "rowsSha256": "0209d4f5de7a67845b203f933b0993f09bd04096cdfd589a00b10c6cbae08ef8"
  }
];
const expectedRowsSha256 = "7b8a6e30121c05874d1efee3b4dfc2dc19c9902aa4077fbc826a1051a44a2c45";
const expectedBounds = [0, 15, 14, 14, 15, 16, 17, 18, 19, 19, 18, 13, 12, 9, 4, 1, 0];

function digest(value) {
  return createHash("sha256").update(JSON.stringify(value)).digest("hex");
}

function triangle(n) {
  return n * (n - 1) / 2;
}

// Convexity minimizes sum choose(degree, 2) at the balanced degree list.
function collisionMinimum(cells, positions) {
  const q = Math.floor(cells / positions);
  const r = cells % positions;
  return positions * triangle(q) + r * q;
}

function layerTypes(labels, budget) {
  const types = [];
  for (let endpoints = 2; endpoints <= budget; endpoints++) {
    for (let cells = 1; cells <= labels; cells++) {
      let cost = Infinity;
      for (let b = 1; b < endpoints; b++) {
        const c = endpoints - b;
        if (cells > b * c) continue;
        cost = Math.min(cost, collisionMinimum(cells, b) + collisionMinimum(cells, c));
      }
      if (cost < Infinity) types.push({cells, endpoints, collisions: cost});
    }
  }
  return types;
}

// Each label pair can collide in at most one matching direction.
// Relax geometry and maximize cells subject to endpoint and pair budgets.
function matchingBound(order, labels) {
  const budget = order - 2 * labels;
  const pairs = triangle(labels);
  const width = pairs + 1;
  const dp = new Int16Array((budget + 1) * width).fill(-1);
  dp[0] = 0;
  const types = layerTypes(labels, budget);
  let largest = 0;
  for (let h = 0; h <= budget; h++) {
    for (let p = 0; p <= pairs; p++) {
      const value = dp[h * width + p];
      if (value < 0) continue;
      largest = Math.max(largest, value);
      for (const type of types) {
        const nextH = h + type.endpoints;
        const nextP = p + type.collisions;
        if (nextH > budget || nextP > pairs) continue;
        const index = nextH * width + nextP;
        dp[index] = Math.max(dp[index], value + type.cells);
      }
    }
  }
  return largest;
}

function criticalPatterns(order, labels, cells, pairBudget = triangle(labels)) {
  const types = layerTypes(labels, order - 2 * labels);
  const out = [];
  function visit(first, left, endpoints, pairs, selected) {
    if (left === 0) {
      out.push(selected.slice());
      return;
    }
    for (let i = first; i < types.length; i++) {
      const type = types[i];
      if (type.cells > left || type.endpoints > endpoints || type.collisions > pairs) continue;
      selected.push(type);
      visit(i, left - type.cells, endpoints - type.endpoints, pairs - type.collisions, selected);
      selected.pop();
    }
  }
  visit(0, cells, order - 2 * labels, pairBudget, []);
  return out;
}

function localCollisionAudit(cells, endpoints) {
  let least = Infinity;
  let cases = 0;
  let maxDegreeAtMinimum = 0;
  const shapes = [];
  for (let b = 1; 2 * b <= endpoints; b++) {
    const c = endpoints - b;
    if (cells > b * c) continue;
    for (let mask = 0; mask < 2 ** (b * c); mask++) {
      let count = 0;
      for (let bits = mask; bits; bits &= bits - 1) {
        count++;
      }
      if (count !== cells) continue;
      const rows = Array(b).fill(0);
      const columns = Array(c).fill(0);
      const occupied = [];
      for (let x = 0; x < b; x++) {
        for (let y = 0; y < c; y++) {
          if (!(mask & (1 << (x * c + y)))) continue;
          rows[x]++;
          columns[y]++;
          occupied.push([x, y]);
        }
      }
      const collisions = [...rows, ...columns]
        .reduce((sum, degree) => sum + degree * (degree - 1) / 2, 0);
      const maxDegree = Math.max(...occupied.map(([x, y]) => rows[x] + columns[y] - 2));
      if (collisions < least) {
        least = collisions;
        cases = 0;
        maxDegreeAtMinimum = 0;
        shapes.length = 0;
      }
      if (collisions === least) {
        cases++;
        maxDegreeAtMinimum = Math.max(maxDegreeAtMinimum, maxDegree);
        if (!shapes.some(shape => shape[0] === b && shape[1] === c)) {
          shapes.push([b, c]);
        }
      }
    }
  }
  return {cells, endpoints, minimumCollisions: least, minimumMatrices: cases, shapes, maxDegreeAtMinimum};
}

function projectionAudit(prime) {
  let projections = 0;
  let minimum = Infinity;
  for (let a = 2; a < prime; a++) {
    for (let b = 2; b < prime; b++) {
      const first = [0, 1, a];
      const second = [0, 1, b];
      for (let coefficient = 1; coefficient < prime; coefficient++) {
        const values = new Set();
        for (const x of first) {
          for (const y of second) values.add((coefficient * x + y) % prime);
        }
        projections++;
        minimum = Math.min(minimum, values.size);
        assert.ok(values.size > 3);
      }
    }
  }
  return {prime, coordinateSets: (prime - 2) ** 2, projections, minimumProjection: minimum};
}

export function runMatching32Audit() {
  // The two inequalities hold for every nonnegative integral degree.
  for (let degree = 0; degree <= 32; degree++) {
    assert.ok(triangle(degree) >= degree - 1);
    assert.ok(triangle(degree) >= 2 * degree - 3);
    assert.equal(triangle(degree) === 2 * degree - 3, degree === 2 || degree === 3);
  }

  const cellBounds = Array.from({length: 17}, (_, labels) => matchingBound(32, labels));
  assert.deepEqual(cellBounds, expectedBounds);
  const critical = [];
  for (let labels = 0; labels <= 16; labels++) {
    for (const pattern of criticalPatterns(32, labels, 19)) {
      critical.push({labels, pattern: pattern.map(type =>
        [type.cells, type.endpoints, type.collisions])});
    }
  }
  assert.deepEqual(critical, [
    {labels: 8, pattern: [[4, 4, 4], [7, 6, 10], [8, 6, 14]]},
    {labels: 8, pattern: [[6, 5, 9], [6, 5, 9], [7, 6, 10]]},
    {labels: 9, pattern: [[1, 2, 0], [9, 6, 18], [9, 6, 18]]},
  ]);

  const local = [[4, 4], [6, 5], [7, 6], [8, 6], [9, 6]]
    .map(([cells, endpoints]) => localCollisionAudit(cells, endpoints));
  assert.deepEqual(local.map(row =>
    [row.minimumCollisions, row.minimumMatrices, row.maxDegreeAtMinimum]),
    [[4, 1, 2], [9, 1, 3], [10, 18, 4], [14, 9, 4], [18, 1, 4]]);
  assert.deepEqual(local[3].shapes, [[3, 3]]);

  // In either eight-label case all 28 label pairs would have to collide.
  // A label omitted by the seven-cell layer has at most six collisions.
  const omittedLabelDegreeBounds = [
    local[0].maxDegreeAtMinimum + local[3].maxDegreeAtMinimum,
    2 * local[1].maxDegreeAtMinimum,
  ];
  assert.deepEqual(omittedLabelDegreeBounds, [6, 6]);
  for (const bound of omittedLabelDegreeBounds) assert.ok(bound < 7);

  const projections = [5, 7, 11].map(projectionAudit);
  assert.deepEqual(projections.map(row => row.projections), [36, 150, 810]);
  assert.deepEqual(projections.map(row => row.minimumProjection), [5, 5, 5]);
  const excludedInternal = Array.from({length: 12}, (_, i) => 436 + 2 * i);
  for (const forbidden of excludedInternal) {
    for (let order = 0; order <= 31; order++) {
      for (let cells = 0; 2 * cells <= triangle(order); cells++) {
        assert.notEqual(triangle(order) - 2 * cells, forbidden);
      }
    }
    assert.ok(forbidden < triangle(32) - 2 * 18);
  }

  return {
    fieldHypothesis: "characteristic different from 3; directions form a matching",
    cellBounds,
    critical,
    local,
    omittedLabelDegreeBounds,
    projections,
    finalCellBound: 18,
    excludedInternal,
  };
}

export function generateMatching32(model = capacityModel(), onProgress = () => {}) {
  assert.equal(model.base, 254);
  assert.equal(model.lastOrder, 507);
  assert.equal(model.cutoff, 31626);
  assert.equal(model.capacity[253].cells, 378);
  assert.equal(model.minimumExcess, 3);

  return configurations.map(configuration => {
    const {target, shift, excludedInternal} = configuration;
    const totals = model.missing.filter(internal => internal > excludedInternal)
      .map(internal => internal + shift);
    const two = homogeneousTwo(target, totals, 256);
    const singleton = homogeneousFixedThird(target, two.remaining, 1, 256);
    const doubleton = homogeneousFixedThird(target, singleton.remaining, 2, 256);
    assert.deepEqual(doubleton.remaining, []);
    const rows = [...two.rows, ...singleton.rows, ...doubleton.rows]
      .sort((a, b) => a[1] - b[1]);
    const phases = [two.rows.length, singleton.rows.length, doubleton.rows.length];
    onProgress({stage: "search", target, required: totals.length, phases});
    return {...configuration, totals, rows, phases};
  });
}

export function verifyMatching32(onProgress = () => {}) {
  const audit = runMatching32Audit();
  const model = capacityModel();
  const finite = [];
  const allRows = [];

  for (const job of generateMatching32(model, onProgress)) {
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
    const row = {
      target: job.target,
      shift: job.shift,
      excludedInternal: job.excludedInternal,
      graphs: job.rows.length,
      phases: job.phases,
      edges,
      palettes,
      maxAnchors,
      rowsSha256: digest(job.rows),
    };
    finite.push(row);
    allRows.push(...job.rows);
    onProgress({stage: "literal", ...row});
  }

  assert.deepEqual(finite, expectedFinite);
  assert.equal(digest(allRows), expectedRowsSha256);
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    targets,
    audit,
    capacity: {
      base: model.base,
      lastOrder: model.lastOrder,
      cutoff: model.cutoff,
      firstOrder: 253,
      firstCells: model.capacity[253].cells,
      minimumExcess: model.minimumExcess,
      tableSha256: digest(model.capacity.map(row => row.cells)),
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
  const result = verifyMatching32(row => console.error(JSON.stringify(row)));
  console.log(JSON.stringify(result, null, 2));
}
