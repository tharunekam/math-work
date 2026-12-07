import assert from "node:assert/strict";
import { createHash } from "node:crypto";

function population(word) {
  word -= (word >>> 1) & 0x55555555;
  word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
  return (((word + (word >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

// One 32-bit word holds the same physical site in 32 independent initial rows.
function initialTriangle(base, rowCount, height) {
  const result = new Int32Array(height);
  for (let site = 0; site < height; site++) {
    let column = 0;
    for (let lane = 0; lane < 32 && base + lane < rowCount; lane++) {
      column |= (((base + lane) >> site) & 1) << lane;
    }
    result[site] = column;
  }
  return result;
}

function tick(triangle, width, wall) {
  let east = wall ? -1 : 0;
  for (let site = 0; site < width - 1; site++) {
    const current = triangle[site];
    triangle[site] = triangle[site + 1] ^ (current | east);
    east = current;
  }
}

function count(p, m) {
  const h = p * m;
  const n = 2 ** h;
  const counts = new Array(p).fill(0);
  const black = (r, t) => t % p === r || t % p === (r + 1) % p;
  for (let base = 0; base < n; base += 32) {
    const initial = initialTriangle(base, n, h);
    const triangle = initial.slice();
    const occupiedLanes = n < 32 ? 2 ** n - 1 : -1;
    const alwaysBlack = new Int32Array(p).fill(occupiedLanes);
    for (let t = 0; t < h; t++) {
      alwaysBlack[t % p] &= triangle[0];
      tick(triangle, h - t, false);
    }
    const clear = ~alwaysBlack.reduce((a, b) => a | b, 0) & occupiedLanes;
    if (clear === 0) continue;
    for (let r = 0; r < p; r++) {
      let live = clear;
      triangle.set(initial);
      for (let t = 0; t < h && live !== 0; t++) {
        const input = black(r, t);
        if (input) live &= black(r, t + 1) ? ~triangle[0] : triangle[0];
        tick(triangle, h - t, input);
      }
      counts[r] += population(live);
    }
  }
  const predicted = (2 ** m - 1) ** (p - 2);
  for (let r = 0; r < p; r++) {
    assert.equal(counts[r], m === 1 && r === p - 1 ? 0 : predicted);
  }
  return { p, m, h, rows: n, counts, predicted };
}

const cases = [];
for (let p = 3; p <= 11; p++) {
  for (let m = 0; m * p <= 22; m++) cases.push(count(p, m));
}
const result = {
  maxWidth: 22,
  caseCount: cases.length,
  phases: cases.reduce((total, c) => total + c.p, 0),
  finiteRows: cases.reduce((total, c) => total + c.rows, 0),
  rotatedRowTests: cases.reduce((total, c) => total + c.rows * c.p, 0),
  wrappedOnePeriodCounts: cases.filter(c => c.m === 1).map(c => [c.p, c.counts[c.p - 1]]),
  sha256: createHash("sha256").update(JSON.stringify(cases)).digest("hex"),
  cases,
};
console.log(JSON.stringify(result, null, 2));
