import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const data = JSON.parse(readFileSync(new URL("pair-certificates.json", import.meta.url)));
for (const {offset: k, factor, potential, overflow, endpoint} of data) {
  const width = k + 2;
  assert.equal(Math.min(...potential), 0);
  assert.equal(Math.max(...potential), overflow);
  for (let row = 0; row < 2 ** width; row++) {
    for (const west of [0,1]) {
      for (const east of [0,1]) {
        const next = (((row << 1) | west) ^ (row | (row >>> 1) | (east << (width - 1)))) % 2 ** width;
        const a = west & row & 1;
        const b = (row >>> (k - 1)) & (row >>> k) & 1;
        assert.ok(a + potential[row] <= factor * b + potential[next]);
      }
    }
  }
  let black = new Set(endpoint.initial_black_sites);
  let leftEvents = 0, centerEvents = 0;
  for (let t = 0; t < endpoint.H; t++) {
    if (black.has(-k - 1) && black.has(-k)) leftEvents++;
    if (black.has(-1) && black.has(0)) centerEvents++;
    const next = new Set();
    const left = Math.min(...black) - 1, right = Math.max(...black) + 1;
    for (let i = left; i <= right; i++) {
      if (black.has(i - 1) !== (black.has(i) || black.has(i + 1))) next.add(i);
    }
    black = next;
  }
  assert.equal(leftEvents - factor * centerEvents, overflow);
  console.log(JSON.stringify({k, local_inputs: 4 * 2 ** width, leftEvents, centerEvents}));
}
