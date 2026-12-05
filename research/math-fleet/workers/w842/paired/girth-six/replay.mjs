import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { additionalTargets, internalGaps, shiftFor, finiteMissing, previousTargets } from "./model.mjs";
import { verifyGraph, triangle } from "../bounded-nine-model.mjs";

function read(name) {
  return readFileSync(new URL(name, import.meta.url), "utf8");
}
function digest(text) {
  return createHash("sha256").update(text).digest("hex");
}

const position = new Map(additionalTargets.map((m, index) => [m, index]));
const words = Math.ceil(additionalTargets.length / 32);
const required = new Map();
let outstanding = 0;
for (const target of additionalTargets) {
  const shift = shiftFor(target);
  const index = position.get(target);
  for (const internal of finiteMissing) {
    const total = internal + shift;
    if (total <= target) continue;
    if (!required.has(total)) required.set(total, new Uint32Array(words));
    required.get(total)[index >>> 5] |= 1 << (index & 31);
    outstanding++;
  }
}
assert.equal(outstanding, 1309933);

function consume(target, total) {
  assert.ok(Number.isSafeInteger(target) && Number.isSafeInteger(total) && total > target);
  const index = position.get(target);
  assert.notEqual(index, undefined);
  const mask = required.get(total);
  assert.ok(mask && (mask[index >>> 5] & (1 << (index & 31))), "unexpected or repeated pair");
  mask[index >>> 5] &= ~(1 << (index & 31));
  outstanding--;
}
function targetsIn(field) {
  const targets = [];
  for (const interval of field.split(";")) {
    assert.ok(/^\d+(?:-\d+)?$/.test(interval));
    const [first, last = first] = interval.split("-").map(Number);
    assert.ok(first <= last && last <= 6561);
    for (let target = first; target <= last; target++) targets.push(target);
  }
  return targets;
}

const totals = {
  homogeneousGraphs: 0, homogeneousPairs: 0, binPairs: 0,
  finiteEdges: 0, prefixPalettes: 0, maximumAnchors: 0
};
const csv = read("./candidate-homogeneous.csv");
const lines = csv.trimEnd().split("\n");
assert.equal(lines.shift(), "total,a,b,d,modes_base3,targets");
for (const line of lines) {
  const fields = line.split(",");
  assert.equal(fields.length, 6);
  const [total, a, b, d, encoded] = fields.slice(0, 5).map(Number);
  assert.ok([total, a, b, d, encoded].every(n => Number.isSafeInteger(n) && n >= 0));
  const targets = targetsIn(fields[5]);
  for (const target of targets) consume(target, total);
  const checked = verifyGraph(targets, total, a, b, d, encoded);
  totals.homogeneousGraphs++;
  totals.homogeneousPairs += targets.length;
  totals.finiteEdges += checked.edges;
  totals.prefixPalettes += checked.patterns;
  totals.maximumAnchors = Math.max(totals.maximumAnchors, checked.order);
}

const gapSet = new Set(internalGaps);
const graphCache = new Map();
function checkBinGraph(graph) {
  const key = JSON.stringify(graph);
  if (graphCache.has(key)) return graphCache.get(key);
  const {order, shifts, left, right, edges} = graph;
  assert.ok(Number.isInteger(order) && order > 0);
  for (const values of [shifts, left, right]) {
    assert.ok(Array.isArray(values) && new Set(values).size === values.length);
    assert.ok(values.every(i => Number.isInteger(i) && i >= 0 && i < order));
  }
  const selectedRight = new Set(right);
  const neighbors = left.map(i => new Set(shifts.map(d => (i + d) % order).filter(j => selectedRight.has(j))));
  const rightDegrees = new Map(right.map(j => [j, 0]));
  let counted = 0;
  for (const row of neighbors) {
    assert.ok(row.size <= 6);
    for (const j of row) {
      rightDegrees.set(j, rightDegrees.get(j) + 1);
      counted++;
    }
  }
  assert.ok([...rightDegrees.values()].every(degree => degree <= 6));
  for (let i = 0; i < neighbors.length; i++) {
    for (let j = i + 1; j < neighbors.length; j++) {
      let common = 0;
      for (const vertex of neighbors[i]) if (neighbors[j].has(vertex)) common++;
      assert.ok(common <= 1);
    }
  }
  assert.equal(counted, edges);
  const checked = {vertices: left.length + right.length, edges: counted};
  graphCache.set(key, checked);
  return checked;
}

const binsText = read("./candidate-bins.json");
for (const {target, total, shift, n, edges, graph} of JSON.parse(binsText)) {
  consume(target, total);
  assert.ok((shift === 1 || shift === 2) && gapSet.has(target - shift));
  assert.ok(Number.isSafeInteger(n) && n >= 0 && n <= 2 * total);
  assert.ok(Number.isSafeInteger(edges) && edges >= 0);
  const bin = checkBinGraph(graph);
  assert.ok(2 * bin.vertices <= n && edges <= bin.edges);
  assert.equal(triangle(n) - 2 * edges + shift, total);
  totals.binPairs++;
}

assert.equal(outstanding, 0);
assert.ok([...required.values()].every(mask => mask.every(word => word === 0)));
assert.equal(totals.homogeneousPairs + totals.binPairs, 1309933);
assert.equal(additionalTargets.length, 1407);
const combined = new Set([...previousTargets, ...additionalTargets]);
assert.equal(combined.size, 1968);
function earlierTriangular(target) {
  for (let k = 3; triangle(k) <= target; k++) {
    if (target - triangle(k) <= 3) return true;
  }
  return false;
}
const previousOnly = [];
for (let target = 3; target <= 245; target++) {
  if (!combined.has(target)) {
    assert.ok(earlierTriangular(target));
    previousOnly.push(target);
  }
}
assert.deepEqual(previousOnly, [79, 138, 211, 212]);
assert.ok(!combined.has(246) && !earlierTriangular(246));
console.log(JSON.stringify({
  ...totals,
  distinctBinGraphs: graphCache.size,
  totalResearchTargets: combined.size,
  fullContiguousRange: [3, 245],
  priorTriangularTargets: previousOnly,
  homogeneousSha256: digest(csv),
  binSha256: digest(binsText)
}, null, 2));
