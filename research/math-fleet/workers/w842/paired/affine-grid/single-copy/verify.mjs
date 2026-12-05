import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {targets, singleCopyCapacity, maximumCells, missingInternalTotals} from "./model.mjs";
import {singleCopyGeometry} from "./geometry.mjs";
import {homogeneousTwo, homogeneousFixedThird} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

export function verify() {
  const geometry = [5, 7].map(singleCopyGeometry);
  const cellBounds = Array.from({length: 14}, (_, labels) =>
    maximumCells(labels, 26 - 2 * labels));
  assert.deepEqual(cellBounds, [0, 12, 14, 15, 15, 15, 15, 14, 12, 10, 9, 4, 1, 0]);
  assert.equal(singleCopyCapacity(128), 191);
  assert.ok(2 * singleCopyCapacity(128) >= 3 * 128 - 6);
  let minimumLargeExcess = Infinity;
  for (let order = 129; order <= 257; order++) {
    const excess = 2 * singleCopyCapacity(order) - 3 * order;
    assert.ok(excess >= 0);
    minimumLargeExcess = Math.min(minimumLargeExcess, excess);
  }
  assert.equal(minimumLargeExcess, 3);
  const missing = missingInternalTotals();
  assert.equal(missing.length, 1866);
  assert.equal(missing.at(-1), 7505);

  const allRows = [];
  const finite = [];
  for (const target of targets) {
    const shift = target - 293;
    const totals = missing.map(colors => colors + shift);
    const required = new Set(totals);
    const two = homogeneousTwo(target, totals, 256);
    const singleton = homogeneousFixedThird(target, two.remaining, 1, 256);
    assert.equal(two.rows.length, 1859);
    assert.equal(singleton.rows.length, 7);
    assert.deepEqual(singleton.remaining, []);
    const rows = [...two.rows, ...singleton.rows].sort((a, b) => a[1] - b[1]);
    let edges = 0;
    let palettes = 0;
    let maxAnchors = 0;
    for (const [m, colors, a, b, d, code] of rows) {
      assert.equal(m, target);
      assert.ok(required.delete(colors));
      const checked = verifyGraph([m], colors, a, b, d, code);
      edges += checked.edges;
      palettes += checked.patterns;
      maxAnchors = Math.max(maxAnchors, checked.order);
    }
    assert.equal(required.size, 0);
    allRows.push(...rows);
    finite.push({
      target,
      shift,
      graphs: rows.length,
      edges,
      palettes,
      maxAnchors,
      phases: [two.rows.length, singleton.rows.length],
    });
  }
  assert.deepEqual(finite.map(row => [row.edges, row.palettes, row.maxAnchors]),
    [[7793974, 2323784, 274], [7319054, 2343240, 274]]);
  const rowsSha256 = createHash("sha256").update(JSON.stringify(allRows)).digest("hex");
  assert.equal(rowsSha256, "075e7afef042208f51da7e96405cf0c9909bfd7d542d453b7369c4bddf167ccc");
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    targets,
    excludedInternal: 293,
    geometry,
    cellBounds,
    minimumLargeExcess,
    requiredPairs: allRows.length,
    finite,
    rowsSha256,
  };
}

if (import.meta.url === new URL(process.argv[1], "file:").href) {
  console.log(JSON.stringify(verify(), null, 2));
}
