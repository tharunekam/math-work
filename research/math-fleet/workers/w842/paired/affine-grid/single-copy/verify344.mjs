import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {singleCopyCapacity, missingInternalTotals} from "./model.mjs";
import {singleCopyGeometry} from "./geometry.mjs";
import {homogeneousTwo, homogeneousFixedThird} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

function maximumTwentyEightCells(labels) {
  const budget = 28 - 2 * labels;
  const limit = labels === 5 ? 2 : labels === 4 || labels === 6 ? 1 : 0;
  const width = limit + 1;
  const values = new Int16Array((budget + 1) * width).fill(-1);
  values[0] = 0;
  for (let used = 0; used <= budget; used++) {
    for (let count = 0; count <= limit; count++) {
      const value = values[used * width + count];
      if (value < 0) continue;
      if (used < budget) {
        const next = (used + 1) * width + count;
        values[next] = Math.max(values[next], value);
      }
      for (let left = 1; left <= budget - used; left++) {
        for (let right = 1; left + right <= budget - used; right++) {
          const endpoints = left + right;
          for (let cells = 1; cells <= Math.min(labels, left * right); cells++) {
            const exceptional =
              (labels === 4 && cells === 4 && endpoints === 4) ||
              (labels === 5 && cells === endpoints && (cells === 4 || cells === 5)) ||
              (labels === 6 && cells === 6 && endpoints === 5);
            const nextCount = count + Number(exceptional);
            if (nextCount > limit) continue;
            const next = (used + endpoints) * width + nextCount;
            values[next] = Math.max(values[next], value + cells);
          }
        }
      }
    }
  }
  return Math.max(...values.slice(budget * width));
}

export function verify344() {
  const geometry = [5, 7].map(singleCopyGeometry);
  const cellBounds = Array.from({length: 15}, (_, labels) => maximumTwentyEightCells(labels));
  assert.deepEqual(cellBounds, [0, 13, 16, 16, 16, 16, 17, 16, 16, 13, 10, 9, 4, 1, 0]);
  assert.equal(singleCopyCapacity(128), 191);
  assert.ok(2 * singleCopyCapacity(128) >= 3 * 128 - 6);
  let minimumLargeExcess = Infinity;
  for (let order = 129; order <= 257; order++) {
    const excess = 2 * singleCopyCapacity(order) - 3 * order;
    assert.ok(excess >= 0);
    minimumLargeExcess = Math.min(minimumLargeExcess, excess);
  }
  assert.equal(minimumLargeExcess, 3);

  const totals = missingInternalTotals().filter(colors => colors > 342)
    .map(colors => colors + 2);
  assert.equal(totals.length, 1837);
  const required = new Set(totals);
  const two = homogeneousTwo(344, totals, 256);
  const singleton = homogeneousFixedThird(344, two.remaining, 1, 256);
  const doubleton = homogeneousFixedThird(344, singleton.remaining, 2, 256);
  assert.deepEqual(doubleton.remaining, []);
  const phases = [two.rows.length, singleton.rows.length, doubleton.rows.length];
  assert.deepEqual(phases, [1746, 87, 4]);
  const rows = [...two.rows, ...singleton.rows, ...doubleton.rows]
    .sort((a, b) => a[1] - b[1]);
  let edges = 0;
  let palettes = 0;
  let maxAnchors = 0;
  for (const [target, colors, a, b, d, code] of rows) {
    assert.equal(target, 344);
    assert.ok(required.delete(colors));
    const checked = verifyGraph([target], colors, a, b, d, code);
    edges += checked.edges;
    palettes += checked.patterns;
    maxAnchors = Math.max(maxAnchors, checked.order);
  }
  assert.equal(required.size, 0);
  assert.deepEqual([edges, palettes, maxAnchors], [7498605, 1992800, 264]);
  const rowsSha256 = createHash("sha256").update(JSON.stringify(rows)).digest("hex");
  assert.equal(rowsSha256, "6ee96476888afbe9355c69dd30fc6c24eac6b6fdcc93ffee15ea9543bc18b6a4");
  return {
    status: "MATHEMATICAL_AND_LITERAL_CHECKS_COMPLETE",
    nativeLean: "pending",
    target: 344,
    internalExcluded: 342,
    geometry,
    cellBounds,
    minimumLargeExcess,
    graphs: rows.length,
    phases,
    edges,
    palettes,
    maxAnchors,
    rowsSha256,
  };
}

if (import.meta.url === new URL(process.argv[1], "file:").href) {
  console.log(JSON.stringify(verify344(), null, 2));
}
