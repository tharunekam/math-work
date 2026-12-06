import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {baseOrder, targets, capacityTable, missingInternalTotals} from "./model.mjs";
import {runCycleAudit} from "./cycle26.mjs";
import {homogeneousTwo, homogeneousFixedThird} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

export function verify() {
  const geometry = runCycleAudit();
  assert.equal(geometry.totalConfigurations, 1610);
  assert.equal(geometry.independentEndpointAudit.configurations, 102);
  for (const field of geometry.fields) {
    for (const section of field.sections) assert.equal(section.maximum, 14);
  }

  const capacities = capacityTable();
  assert.equal(capacities[177], 265);
  assert.ok(2 * capacities[177] >= 3 * 177 - 6);
  let minimumLargeExcess = Infinity;
  for (let order = baseOrder; order < 2 * baseOrder; order++) {
    const excess = 2 * capacities[order] - 3 * order;
    assert.ok(excess >= 0);
    minimumLargeExcess = Math.min(minimumLargeExcess, excess);
  }
  assert.equal(minimumLargeExcess, 6);
  const missing = missingInternalTotals(capacities);
  assert.equal(missing.length, 2754);
  assert.equal(missing.at(-1), 14541);

  const rows = [];
  const finite = [];
  for (const target of targets) {
    const shift = target - 295;
    const totals = missing.map(colors => colors + shift);
    const required = new Set(totals);
    const two = homogeneousTwo(target, totals, 512);
    const singleton = homogeneousFixedThird(target, two.remaining, 1, 512);
    const doubleton = homogeneousFixedThird(target, singleton.remaining, 2, 512);
    assert.deepEqual(doubleton.remaining, []);
    const part = [...two.rows, ...singleton.rows, ...doubleton.rows]
      .sort((a, b) => a[1] - b[1]);
    let edges = 0;
    let palettes = 0;
    let maxAnchors = 0;
    for (const [m, colors, a, b, d, code] of part) {
      assert.equal(m, target);
      assert.ok(required.delete(colors));
      const checked = verifyGraph([m], colors, a, b, d, code);
      edges += checked.edges;
      palettes += checked.patterns;
      maxAnchors = Math.max(maxAnchors, checked.order);
    }
    assert.equal(required.size, 0);
    rows.push(...part);
    finite.push({
      target,
      shift,
      graphs: part.length,
      edges,
      palettes,
      maxAnchors,
      phases: [two.rows.length, singleton.rows.length, doubleton.rows.length],
    });
  }
  assert.deepEqual(finite.map(row => row.phases), [[2726, 25, 3], [2710, 41, 3]]);
  assert.deepEqual(finite.map(row => [row.edges, row.palettes, row.maxAnchors]),
    [[19360100, 5746276, 330], [20242627, 6348250, 330]]);
  const rowsSha256 = createHash("sha256").update(JSON.stringify(rows)).digest("hex");
  assert.equal(rowsSha256, "8f9d7c9e0b4465fb2d6ddcb789de662dad42b29dfb65bcf720877c474a655ca9");
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    targets,
    excludedInternal: 295,
    geometry,
    baseOrder,
    boundaryOrder: 177,
    boundaryCapacity: capacities[177],
    minimumLargeExcess,
    requiredPairs: rows.length,
    finite,
    rowsSha256,
  };
}

if (import.meta.url === new URL(process.argv[1], "file:").href) {
  console.log(JSON.stringify(verify(), null, 2));
}
