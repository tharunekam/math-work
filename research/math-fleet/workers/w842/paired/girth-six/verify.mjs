import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {
  triangular, capacity, pairMinimum, offsetsFor, smallOffsets, largeOffsets,
  previousTargets, internalGaps, shifts, additionalTargets, finiteMissing,
  shiftFor, residualTotalsFor, residualTargetsFor, residualPairCount
} from "./model.mjs";

function auditModel() {
  // Independent optimization over every degree sequence sum, with degrees 0..6.
  const infinity = 1e9, maxVertices = 80, maxEdges = 480;
  const dp = Array.from({length: maxVertices + 1},
    () => new Float64Array(maxEdges + 1).fill(infinity));
  dp[0][0] = 0;
  let convexityChecks = 0;
  for (let vertices = 1; vertices <= maxVertices; vertices++) {
    for (let edges = 0; edges <= 6 * vertices; edges++) {
      for (let degree = 0; degree <= Math.min(6, edges); degree++) {
        dp[vertices][edges] = Math.min(dp[vertices][edges],
          dp[vertices - 1][edges - degree] + triangular(degree));
      }
      assert.equal(dp[vertices][edges], pairMinimum(edges, vertices));
      convexityChecks++;
    }
  }
  const bounds = Array(maxVertices + 1).fill(0);
  for (let q = 0; q <= maxVertices; q++) {
    for (let a = 0; a <= q; a++) {
      const b = q - a;
      for (let edges = 0; edges <= Math.min(a * b, 6 * a, 6 * b); edges++) {
        if (dp[b][edges] <= triangular(a) && dp[a][edges] <= triangular(b)) {
          bounds[q] = Math.max(bounds[q], edges);
        }
      }
    }
    assert.equal(bounds[q], capacity(q));
    if (q) assert.ok(bounds[q] >= bounds[q - 1]);
  }

  // Check actual common neighbors for every small circulant, as well as its
  // modular difference certificate and both side degrees.
  let rowPairs = 0;
  assert.equal(smallOffsets.length, 35);
  for (let order = 1; order <= 34; order++) {
    const offsets = offsetsFor(order);
    assert.ok(offsets.length <= 6 && new Set(offsets).size === offsets.length);
    assert.ok(offsets.every(x => Number.isInteger(x) && x >= 0 && x < order));
    const differences = [];
    for (const a of offsets) for (const b of offsets) {
      if (a !== b) differences.push((a - b + order) % order);
    }
    assert.equal(new Set(differences).size, differences.length);
    assert.ok(!differences.includes(0));
    const neighborhoods = Array.from({length: order}, (_, row) =>
      new Set(offsets.map(offset => (row + offset) % order)));
    const rightDegrees = Array(order).fill(0);
    for (const neighbors of neighborhoods) for (const column of neighbors) rightDegrees[column]++;
    assert.ok(rightDegrees.every(degree => degree === offsets.length));
    for (let a = 0; a < order; a++) for (let b = a + 1; b < order; b++) {
      assert.ok([...neighborhoods[a]].filter(x => neighborhoods[b].has(x)).length <= 1);
      rowPairs++;
    }
  }
  const differences = [];
  for (const a of largeOffsets) for (const b of largeOffsets) {
    if (a !== b) differences.push(a - b);
  }
  assert.equal(differences.length, 30);
  assert.equal(new Set(differences).size, 30);
  assert.ok(differences.every(x => x !== 0 && Math.abs(x) <= 17));
  assert.equal(largeOffsets.length, 6);

  const possible = new Set();
  for (let s = 0; s < 160; s++) for (let edges = 0; edges <= bounds[Math.floor(s / 2)]; edges++) {
    const k = triangular(s) - 2 * edges;
    if (k >= 0 && k <= 9591) possible.add(k);
  }
  const expectedGaps = Array.from({length: 9592}, (_, k) => k).filter(k => !possible.has(k));
  assert.deepEqual(internalGaps, expectedGaps);
  assert.equal(internalGaps.length, 908);
  assert.equal(internalGaps.at(-1), 6559);
  assert.equal(shifts.length, 1816);
  assert.equal(previousTargets.length, 561);
  assert.equal(additionalTargets.length, 1407);
  assert.equal(finiteMissing.length, 1635);
  assert.equal(finiteMissing.at(-1), 9111);
  assert.equal(residualPairCount(), 1309933);

  // The tail has four parity residues. Every step n -> n+4 adds 12 edges'
  // worth of color-loss capacity; the even predecessor difference adds 12,
  // while the odd predecessor difference adds 4.
  assert.equal(triangular(139) + 1, 9592);
  for (let n = 140; n <= 143; n++) {
    const prior = n % 2 ? n - 1 : n - 3;
    assert.ok(triangular(n) - triangular(prior) <= 12 * Math.floor(n / 4));
  }
  assert.equal(triangular(160) - 6 * Math.floor(160 / 2), 12240);
  assert.ok(12240 > 9591);

  const gaps = new Set(internalGaps), missing = new Set(finiteMissing);
  let pairCount = 0;
  for (const target of additionalTargets) {
    const shift = shiftFor(target);
    assert.ok(gaps.has(target - shift));
    for (const total of residualTotalsFor(target)) {
      assert.ok(total > target && missing.has(total - shift));
      pairCount++;
    }
  }
  assert.equal(pairCount, 1309933);
  let byTotal = 0;
  for (let total = 0; total <= 9593; total++) {
    for (const target of residualTargetsFor(total)) {
      assert.ok(total > target && missing.has(total - shiftFor(target)));
      byTotal++;
    }
  }
  assert.equal(byTotal, pairCount);

  const conditional = new Set([...previousTargets, ...additionalTargets]);
  assert.equal(conditional.size, 1968);
  const earlierOnly = [];
  for (let target = 3; target <= 245; target++) if (!conditional.has(target)) earlierOnly.push(target);
  assert.deepEqual(earlierOnly, [79, 138, 211, 212]);
  assert.ok(!conditional.has(246));
  return {status: "ARITHMETIC_AUDIT_PASSED", finiteCertificateVerifier: "replay.mjs",
    convexityChecks, smallCirculants: 34, smallRowPairs: rowPairs,
    internalGaps: 908, largestInternalGap: 6559, shiftedTargets: 1816,
    additionalTargets: 1407, finiteMissing: 1635, largestFiniteMissing: 9111,
    residualPairs: pairCount, conditionalUnion: 1968,
    conditionalRangeWithEarlierTriangularFamilies: [3, 245]};
}

const report = auditModel();
const hashes = {
  internalGaps: "a3e25fcf97c0f6cc98535d83538f252c59cb7a352a9a32ce22da558836e97c2d",
  shifts: "b61ff7c70720bcb54f66be99efcfe134899310def32ae97e69f7dff729783a53",
  additionalTargets: "51b6b117e50fa3f8cd7988210e7a2e8f672df862b7c9fc9e2714ef62b39d2cfd",
  finiteMissing: "33eede251c443cbeed46e49e0cc283af5003a6b4077207a52494d228cda6a2ab"
};
for (const [name, values] of Object.entries({internalGaps, shifts, additionalTargets, finiteMissing})) {
  const digest = createHash("sha256").update(JSON.stringify(values)).digest("hex");
  assert.equal(digest, hashes[name]);
}
console.log(JSON.stringify(report, null, 2));
