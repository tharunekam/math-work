import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {checkTop} from "./collision-packing.mjs";
import {higherCapacity} from "./higher-capacity.mjs";
import {homogeneousMany} from "./homogeneous-many.mjs";
import {partialSafe} from "./higher-tail.mjs";
import {matchingBound} from "./matching34.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const triangle = n => n * (n - 1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

// Each row gives anchor order, cell bound, excluded internal count, and shifts.
export const profiles = [
  [42, 27, 805, [5]],
  [44, 29, 886, [3, 4, 5]],
  [46, 32, 969, [3, 4, 5]],
  [48, 34, 1058, [3, 4, 5]],
  [50, 36, 1151, [3, 4, 5]],
  [52, 39, 1246, [3, 4, 5]],
  [54, 41, 1347, [3, 4, 5]],
  [56, 44, 1450, [3, 4, 5]],
  [58, 46, 1559, [3, 4, 5]],
  [60, 48, 1672, [3, 4, 5]],
  [62, 51, 1787, [3, 4, 5]],
  [64, 53, 1908, [3, 4, 5]],
  [66, 56, 2031, [3, 4, 5]],
  [68, 58, 2160, [3, 4, 5]],
  [70, 61, 2291, [3, 4, 5]],
  [72, 63, 2428, [3, 4, 5]],
];

function makeJobs() {
  const {missing} = higherCapacity();
  const jobs = [];
  for (const [order, bound, internal, shifts] of profiles) {
    if (order <= 50) {
      const top = checkTop(order);
      assert.equal(top.surviving.length, 0);
      assert.equal(top.original - 1, bound);
    } else {
      const values = Array.from({length: order / 2 + 1}, (_, labels) =>
        matchingBound(order, labels));
      assert.equal(Math.max(...values), bound);
    }
    assert.ok(triangle(order - 2) < internal);
    assert.ok(internal < triangle(order) - 2 * bound);
    assert.equal(internal % 2, triangle(order) % 2);
    assert.notEqual(triangle(order - 1) % 2, internal % 2);
    for (const h of shifts) {
      const target = internal + h;
      assert.ok(partialSafe(target, h));
      const totals = missing.filter(k => k > internal).map(k => k + h);
      jobs.push({target, h, internal, order, bound, totals});
    }
  }
  assert.equal(new Set(jobs.map(job => job.target)).size, jobs.length);
  return jobs;
}

function findWitnesses(jobs) {
  const passes = [];
  let pending = jobs;
  for (const [markerSize, bound] of [[0, 384], [1, 320], [2, 256]]) {
    const results = homogeneousMany(pending, markerSize, bound);
    passes.push(new Map(results.map(row => [row.target, row.rows])));
    pending = results.filter(row => row.remaining.length).map(row =>
      ({target: row.target, totals: row.remaining}));
  }
  assert.equal(pending.length, 0);
  return passes;
}

export function verifyMatchingHigherTails() {
  const jobs = makeJobs();
  const passes = findWitnesses(jobs);
  const graphs = new Map();
  const resultByTarget = new Map();
  for (const job of jobs) {
    const {target, h, internal, order, bound, totals} = job;
    const phases = passes.map(pass => pass.get(target) ?? []);
    const rows = phases.flat().sort((a, b) => a[1] - b[1]);
    assert.deepEqual(rows.map(row => row[1]), totals);
    resultByTarget.set(target, {target, h, internal, order, bound, graphs: rows.length,
      phases: phases.map(phase => phase.length), edges: 0, patterns: 0, maxAnchors: 0,
      rowsSha256: digest(rows)});
    for (const [m, ...parameters] of rows) {
      const key = parameters.join(",");
      if (!graphs.has(key)) graphs.set(key, {parameters, targets: []});
      graphs.get(key).targets.push(m);
    }
  }

  let literalEdges = 0;
  let literalPatterns = 0;
  for (const {parameters, targets} of graphs.values()) {
    const graph = verifyGraph(targets, ...parameters);
    literalEdges += graph.edges;
    literalPatterns += graph.patterns;
    for (const m of targets) {
      const result = resultByTarget.get(m);
      result.edges += graph.edges;
      result.patterns += graph.patterns;
      result.maxAnchors = Math.max(result.maxAnchors, graph.order);
    }
  }
  const results = [...resultByTarget.values()];
  const sum = key => results.reduce((n, row) => n + row[key], 0);
  const resultSha256 = digest(results);
  assert.equal(resultSha256, "a8748616c2a45cfeb537015ebfcf72c7378a37cd051b56abe46ffa4e5554daf1");
  return {targets: results.length, graphs: sum("graphs"), uniqueGraphs: graphs.size,
    literalEdges, literalPatterns, perTargetEdges: sum("edges"),
    perTargetPatterns: sum("patterns"), maxAnchors: Math.max(...results.map(r => r.maxAnchors)),
    resultSha256, results};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyMatchingHigherTails(), null, 2));
}
