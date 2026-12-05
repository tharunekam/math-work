import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { attainablePalettes, maximumLocalEdges, triangle, verifyGraph } from "../bounded-nine-model.mjs";

function read(name) {
  return readFileSync(new URL(name, import.meta.url), "utf8");
}
function hereditaryGaps() {
  const possible = new Set();
  for (let anchors = 0; anchors < 160; anchors++) {
    const q = Math.floor(anchors / 2);
    const local = q <= 9 ? 11 : Math.floor(11 * q * (q - 1) / 72);
    const capacity = Math.min(Math.floor(q * q / 4), 3 * q, local);
    for (let edges = 0; edges <= capacity; edges++) {
      possible.add(triangle(anchors) - 2 * edges);
    }
  }
  // At 160 anchors the increasing lower bound T(s)-3s is already >7503.
  assert.ok(triangle(160) - 3 * 160 > triangle(123));
  const gaps = new Set();
  for (let k = 0; k <= triangle(123); k++) {
    if (!possible.has(k)) gaps.add(k);
  }
  assert.equal(gaps.size, 134);
  assert.equal(Math.max(...gaps), 597);
  return gaps;
}

const previous = JSON.parse(read("../all-c-targets-480.json"));
assert.equal(new Set(previous).size, 480);
const gaps = hereditaryGaps();
const shifted = new Set([...gaps].flatMap(k => [k + 1, k + 2]));
assert.equal(shifted.size, 268);
const prior = new Set(previous);
const targets = [...shifted].filter(m => !prior.has(m)).sort((a, b) => a - b);
assert.equal(targets.length, 79);
const combined = [...new Set([...previous, ...targets, 135])].sort((a, b) => a - b);
assert.equal(combined.length, 560);
assert.deepEqual(JSON.parse(read("../all-c-targets-560.json")), combined);
const triangular = m => {
  for (let k = 3; triangle(k) <= m; k++) if (m - triangle(k) <= 3) return true;
  return false;
};
const priorOnly = [];
for (let m = 3; m <= 166; m++) {
  if (!combined.includes(m)) {
    assert.ok(triangular(m));
    priorOnly.push(m);
  }
}
assert.deepEqual(priorOnly, [79, 138]);
assert.ok(!combined.includes(167) && !triangular(167));

const attained = attainablePalettes();
const outstanding = new Set();
const pair = (m, c) => [m, c].join(",");
for (const m of targets) {
  const shift = gaps.has(m - 1) ? 1 : 2;
  assert.ok(gaps.has(m - shift));
  for (let k = m - shift + 1; k <= triangle(123); k++) {
    if (!attained.has(k)) outstanding.add(pair(m, k + shift));
  }
}
assert.equal(outstanding.size, 96109);

const totals = { templates: 0, homogeneousPairs: 0, patterns: 0, edges: 0, maxOrder: 0, localPairs: 0 };
const data = read("./homogeneous.csv").trimEnd().split("\n");
assert.equal(data.shift(), "total,a,b,d,modes_base3,target_mask_hex");
for (const line of data) {
  const fields = line.split(",");
  assert.equal(fields.length, 6);
  const [total, a, b, d, modes] = fields.slice(0, 5).map(Number);
  assert.ok([total, a, b, d, modes].every(v => Number.isSafeInteger(v) && v >= 0));
  assert.ok(/^[0-9a-f]+$/.test(fields[5]));
  const mask = BigInt("0x" + fields[5]);
  assert.ok(mask > 0n && mask < (1n << BigInt(targets.length)));
  const forbidden = targets.filter((_, i) => (mask & (1n << BigInt(i))) !== 0n);
  for (const m of forbidden) assert.ok(outstanding.delete(pair(m, total)), "unexpected homogeneous pair");
  const graph = verifyGraph(forbidden, total, a, b, d, modes);
  totals.templates++;
  totals.homogeneousPairs += forbidden.length;
  totals.patterns += graph.patterns;
  totals.edges += graph.edges;
  totals.maxOrder = Math.max(totals.maxOrder, graph.order);
}

for (const {target, total, shift, anchors, offsets} of JSON.parse(read("./local-circulants.json"))) {
  assert.ok(outstanding.delete(pair(target, total)), "unexpected circulant pair");
  assert.ok(shift === 1 || shift === 2);
  const order = Math.floor(anchors / 4);
  assert.ok(offsets.every(d => Number.isInteger(d) && d >= 0 && d < order));
  assert.equal(offsets.length, new Set(offsets).size);
  const retained = (triangle(anchors) - total + shift) / 2;
  assert.ok(Number.isInteger(retained) && retained >= 0 && retained <= order * offsets.length);
  for (let s = 0; s <= anchors; s++) {
    const q = Math.floor(s / 2);
    const needed = (triangle(s) - target + shift) / 2;
    const capacity = Math.min(Math.floor(q * q / 4), Math.floor(q / 2) * offsets.length, retained);
    if (!Number.isInteger(needed) || needed < 0 || needed > capacity) continue;
    assert.ok(maximumLocalEdges(order, offsets, q) < needed);
  }
  totals.localPairs++;
}
assert.equal(outstanding.size, 0);
assert.deepEqual(totals, {
  templates: 11201, homogeneousPairs: 96103, patterns: 25868438,
  edges: 67520672, maxOrder: 249, localPairs: 6
});
console.log(JSON.stringify(totals));
