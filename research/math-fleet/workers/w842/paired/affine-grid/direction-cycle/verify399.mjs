import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {capacityModel, auditCapacity} from "./matching347.mjs";
import {homogeneousTwo, homogeneousFixedThird} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

function maximumThirtyMatchingCells(labels) {
  const budget = 30 - 2 * labels;
  const values = new Int16Array(budget + 1).fill(-1);
  values[0] = 0;
  for (let used = 0; used <= budget; used++) {
    if (values[used] < 0) continue;
    for (let endpoints = 2; used + endpoints <= budget; endpoints++) {
      const cells = Math.min(labels, Math.floor(endpoints * endpoints / 4));
      values[used + endpoints] = Math.max(
        values[used + endpoints],
        values[used] + cells
      );
    }
  }
  const pairBound = Math.floor((budget + labels * (labels - 1) / 2) / 2);
  return Math.min(Math.max(...values), pairBound);
}

export function verify399() {
  const cellBounds = Array.from({length: 16}, (_, labels) =>
    maximumThirtyMatchingCells(labels));
  assert.deepEqual(cellBounds, [0, 14, 13, 13, 14, 15, 16, 18, 17, 18, 13, 11, 9, 4, 1, 0]);
  assert.equal(Math.max(...cellBounds), 18);

  const model = capacityModel();
  const primitiveAudit = auditCapacity(model);
  const totals = model.missing.filter(internal => internal > 397)
    .map(internal => internal + 2);
  assert.equal(totals.length, 4475);
  assert.equal(totals.at(-1), 29896);
  const required = new Set(totals);
  const two = homogeneousTwo(399, totals, 256);
  const singleton = homogeneousFixedThird(399, two.remaining, 1, 256);
  const doubleton = homogeneousFixedThird(399, singleton.remaining, 2, 256);
  assert.deepEqual(doubleton.remaining, []);
  const phases = [two.rows.length, singleton.rows.length, doubleton.rows.length];
  assert.deepEqual(phases, [4410, 63, 2]);
  const rows = [...two.rows, ...singleton.rows, ...doubleton.rows]
    .sort((a, b) => a[1] - b[1]);

  let edges = 0;
  let palettes = 0;
  let maxAnchors = 0;
  for (const [target, colors, a, b, d, code] of rows) {
    assert.equal(target, 399);
    assert.ok(required.delete(colors));
    const checked = verifyGraph([target], colors, a, b, d, code);
    edges += checked.edges;
    palettes += checked.patterns;
    maxAnchors = Math.max(maxAnchors, checked.order);
  }
  assert.equal(required.size, 0);
  assert.deepEqual([edges, palettes, maxAnchors], [71874854, 23906310, 344]);
  const rowsSha256 = createHash("sha256").update(JSON.stringify(rows)).digest("hex");
  assert.equal(rowsSha256, "3bd8afdd9fd4ccb4c27bc9f845b0310a8d8487863b3bee8fc157ba2fe6ca45b7");
  const requiredTotalsSha256 = createHash("sha256").update(JSON.stringify(totals)).digest("hex");
  assert.equal(requiredTotalsSha256, "4b9c44d25ebc45cf9dc2487fef213fe208c4d75bacebbcb10c513d87160c56ed");

  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    target: 399,
    internalExcluded: 397,
    cellBounds,
    capacity: {
      base: model.base,
      cutoff: model.cutoff,
      boundaryOrder: 253,
      boundaryCells: model.capacity[253].cells,
      minimumLargeExcess: model.minimumExcess,
      primitiveAudit,
    },
    graphs: rows.length,
    phases,
    edges,
    palettes,
    maxAnchors,
    rowsSha256,
    requiredTotalsSha256,
  };
}

if (import.meta.url === new URL(process.argv[1], "file:").href) {
  console.log(JSON.stringify(verify399(), null, 2));
}
