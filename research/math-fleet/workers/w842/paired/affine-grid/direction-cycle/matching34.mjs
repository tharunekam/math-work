import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {capacityModel} from "./matching347.mjs";
import {homogeneousMarkersMany} from "./homogeneous-markers-many.mjs";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

export const targets = [512, 513, 514, 515, 518, 519, 520, 521];
export const markerSizes = [1, 2, 3, 4, 5, 7];

const expectedIdentity = [
  {
    "target": 512,
    "shift": 1,
    "excludedInternal": 511,
    "graphs": 4420,
    "phases": [
      4231,
      154,
      31,
      3,
      1,
      0,
      0
    ],
    "rowsSha256": "0aa9895b46946089c392156d07ea8d0849a3d3134abd9663336226cb3ea946f4"
  },
  {
    "target": 513,
    "shift": 2,
    "excludedInternal": 511,
    "graphs": 4420,
    "phases": [
      4288,
      117,
      13,
      1,
      1,
      0,
      0
    ],
    "rowsSha256": "92008c6e6f24df6b532fda7e064eac4206552cf7c7b5d0921db1b76298207189"
  },
  {
    "target": 514,
    "shift": 1,
    "excludedInternal": 513,
    "graphs": 4419,
    "phases": [
      4245,
      132,
      39,
      2,
      1,
      0,
      0
    ],
    "rowsSha256": "dae6a874a2f81590b47dd81a5bc6a9cdb7c4d51f9f95d629c28a014651dadd12"
  },
  {
    "target": 515,
    "shift": 2,
    "excludedInternal": 513,
    "graphs": 4419,
    "phases": [
      4175,
      214,
      28,
      2,
      0,
      0,
      0
    ],
    "rowsSha256": "1a8dda1ae124f178a5c9df085ba79eecd00afd7f0931ee9e2fc280f18852e8d7"
  },
  {
    "target": 518,
    "shift": 1,
    "excludedInternal": 517,
    "graphs": 4417,
    "phases": [
      3998,
      367,
      49,
      3,
      0,
      0,
      0
    ],
    "rowsSha256": "a5aecb77435baebc6659dfe140939e0fc3eee20160dc05b0661813f67a896c10"
  },
  {
    "target": 519,
    "shift": 2,
    "excludedInternal": 517,
    "graphs": 4417,
    "phases": [
      4212,
      189,
      15,
      1,
      0,
      0,
      0
    ],
    "rowsSha256": "9d28ec5d16f4fc3a52b370fd0d9a15486e7af45b717d62ad49a9169259fe4c8e"
  },
  {
    "target": 520,
    "shift": 1,
    "excludedInternal": 519,
    "graphs": 4416,
    "phases": [
      4198,
      191,
      25,
      0,
      0,
      1,
      1
    ],
    "rowsSha256": "39422ccdae43fb350a4e1ade2c9de43d4163ed745a6c2d9965fcdeb6d79cd35b"
  },
  {
    "target": 521,
    "shift": 2,
    "excludedInternal": 519,
    "graphs": 4416,
    "phases": [
      4204,
      199,
      12,
      1,
      0,
      0,
      0
    ],
    "rowsSha256": "5dbc68d8453ff3f52fd771eb0f29d499606574679ba4a7c400411554edad2034"
  }
];
const expectedRowsSha256 = "31a219bbf964c1c2507f2a76fdc74fbe55d0826856640f4f6022808a78462afc";

function digest(value) {
  return createHash("sha256").update(JSON.stringify(value)).digest("hex");
}

function triangle(n) {
  return n * (n - 1) / 2;
}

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

export function matchingBound(order, labels) {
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

export function criticalPatterns(order, labels, cells, pairBudget = triangle(labels)) {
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

function layerRatioAudit() {
  let cases = 0;
  for (let b = 0; b <= 34; b++) {
    for (let c = 0; b + c <= 34; c++) {
      const h = b + c;
      for (let cells = 0; cells <= Math.min(12, b * c); cells++) {
        if (cells <= 10) {
          assert.ok(2 * cells <= 3 * h);
          if (cells > 0 && 2 * cells === 3 * h) {
            assert.equal(cells, 9);
            assert.equal(h, 6);
          }
        }
        if (cells <= 11) assert.ok(3 * cells <= 5 * h);
        assert.ok(cells <= 2 * h);
        cases++;
      }
    }
  }
  for (let degree = 0; degree <= 34; degree++) {
    assert.ok(triangle(degree) >= degree - 1);
    assert.ok(triangle(degree) >= 2 * degree - 3);
    assert.equal(triangle(degree) === 2 * degree - 3, degree === 2 || degree === 3);
  }
  return {endpointCases: cases, degreeCases: 35};
}

export function gridLineAudit(prime) {
  let directions = 0;
  let maximumLine = 0;
  let maximumTripleLines = 0;
  let maximumOnThreeLines = 0;
  let minimumProjectionClasses = Infinity;
  for (let a = 2; a < prime; a++) {
    for (let b = 2; b < prime; b++) {
      for (let slope = 1; slope < prime; slope++) {
        const counts = new Uint8Array(prime);
        for (const x of [0, 1, a]) {
          for (const y of [0, 1, b]) {
            const intercept = ((y - slope * x) % prime + prime) % prime;
            counts[intercept]++;
          }
        }
        const ordered = Array.from(counts).sort((x, y) => y - x);
        const tripleLines = ordered.filter(count => count === 3).length;
        const onThreeLines = ordered.slice(0, 3).reduce((sum, count) => sum + count, 0);
        assert.ok(ordered[0] <= 3);
        assert.ok(tripleLines <= 1);
        assert.ok(onThreeLines <= 7);
        directions++;
        maximumLine = Math.max(maximumLine, ordered[0]);
        maximumTripleLines = Math.max(maximumTripleLines, tripleLines);
        maximumOnThreeLines = Math.max(maximumOnThreeLines, onThreeLines);
        minimumProjectionClasses = Math.min(
          minimumProjectionClasses, ordered.filter(count => count > 0).length
        );
      }
    }
  }
  return {
    prime,
    coordinatePairs: (prime - 2) ** 2,
    directions,
    maximumLine,
    maximumTripleLines,
    maximumOnThreeLines,
    minimumProjectionClasses,
  };
}

export function runMatching34Audit() {
  const ratios = layerRatioAudit();
  const cellBounds = Array.from({length: 18}, (_, labels) => matchingBound(34, labels));
  assert.deepEqual(cellBounds, [0, 16, 15, 15, 16, 17, 18, 20, 20, 21, 20, 18, 14, 13, 9, 4, 1, 0]);

  const critical = [];
  for (let labels = 0; labels <= 17; labels++) {
    for (const pattern of criticalPatterns(34, labels, 21)) {
      critical.push({labels, pattern: pattern.map(type =>
        [type.cells, type.endpoints, type.collisions])});
    }
  }
  assert.deepEqual(critical, [
    {labels: 9, pattern: [[4, 4, 4], [8, 6, 14], [9, 6, 18]]},
    {labels: 9, pattern: [[6, 5, 9], [6, 5, 9], [9, 6, 18]]},
  ]);

  const local = [[4, 4], [6, 5], [8, 6], [9, 6]]
    .map(([cells, endpoints]) => localCollisionAudit(cells, endpoints));
  assert.deepEqual(local.map(row =>
    [row.minimumCollisions, row.minimumMatrices, row.maxDegreeAtMinimum]),
    [[4, 1, 2], [9, 1, 3], [14, 9, 4], [18, 1, 4]]);
  assert.deepEqual(local[2].shapes, [[3, 3]]);
  assert.deepEqual(local[3].shapes, [[3, 3]]);

  const fields = [5, 7, 11].map(gridLineAudit);
  assert.deepEqual(fields.map(row => row.directions), [36, 150, 810]);
  assert.ok(fields.every(row =>
    row.maximumTripleLines === 1 && row.maximumOnThreeLines === 7));

  const excludedInternal = Array.from({length: 12}, (_, i) => 497 + 2 * i);
  for (const forbidden of excludedInternal) {
    for (let order = 0; order <= 33; order++) {
      for (let cells = 0; 2 * cells <= triangle(order); cells++) {
        assert.notEqual(triangle(order) - 2 * cells, forbidden);
      }
    }
    assert.ok(forbidden < triangle(34) - 2 * 20);
  }
  return {
    fieldHypothesis: "characteristic different from 3; directions form a matching",
    ratios,
    cellBounds,
    critical,
    local,
    fields,
    finalCellBound: 20,
    excludedInternal,
  };
}

export function generateMatching34(model = capacityModel(), onProgress = () => {}) {
  assert.equal(model.base, 254);
  assert.equal(model.lastOrder, 507);
  assert.equal(model.cutoff, 31626);
  assert.equal(model.capacity[253].cells, 378);
  assert.equal(model.minimumExcess, 3);

  const jobs = targets.map(target => {
    const shift = target % 2 === 0 ? 1 : 2;
    const excludedInternal = target - shift;
    const totals = model.missing.filter(internal => internal > excludedInternal)
      .map(internal => internal + shift);
    const two = homogeneousTwo(target, totals, 256);
    return {
      target,
      shift,
      excludedInternal,
      totals,
      rows: two.rows,
      remaining: two.remaining,
      phases: [two.rows.length],
    };
  });
  onProgress({
    stage: "two-class",
    targets: jobs.map(job => ({
      target: job.target,
      rows: job.rows.length,
      remaining: job.remaining.length,
    })),
  });

  for (const markerSize of markerSizes) {
    onProgress({
      stage: "marker-start",
      markerSize,
      remaining: jobs.reduce((sum, job) => sum + job.remaining.length, 0),
    });
    const results = homogeneousMarkersMany(
      jobs.map(job => ({target: job.target, totals: job.remaining})),
      markerSize,
      256
    );
    for (let i = 0; i < jobs.length; i++) {
      assert.equal(results[i].target, jobs[i].target);
      jobs[i].rows.push(...results[i].rows);
      jobs[i].remaining = results[i].remaining;
      jobs[i].phases.push(results[i].rows.length);
    }
    onProgress({
      stage: "marker-complete",
      markerSize,
      rows: results.reduce((sum, result) => sum + result.rows.length, 0),
      remaining: jobs.reduce((sum, job) => sum + job.remaining.length, 0),
    });
  }

  for (const job of jobs) {
    assert.deepEqual(job.remaining, []);
    job.rows.sort((a, b) => a[1] - b[1]);
  }
  return jobs;
}

export function verifyMatching34(onProgress = () => {}) {
  const audit = runMatching34Audit();
  const model = capacityModel();
  const finite = [];
  const allRows = [];
  const jobs = generateMatching34(model, onProgress);

  for (let index = 0; index < jobs.length; index++) {
    const job = jobs[index];
    const identity = {
      target: job.target,
      shift: job.shift,
      excludedInternal: job.excludedInternal,
      graphs: job.rows.length,
      phases: job.phases,
      rowsSha256: digest(job.rows),
    };
    assert.deepEqual(identity, expectedIdentity[index]);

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
    const row = {...identity, edges, palettes, maxAnchors};
    finite.push(row);
    allRows.push(...job.rows);
    onProgress({stage: "literal", ...row});
  }

  assert.equal(digest(allRows), expectedRowsSha256);
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    targets,
    markerSizes,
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
  const result = verifyMatching34(row => console.error(JSON.stringify(row)));
  console.log(JSON.stringify(result, null, 2));
}
