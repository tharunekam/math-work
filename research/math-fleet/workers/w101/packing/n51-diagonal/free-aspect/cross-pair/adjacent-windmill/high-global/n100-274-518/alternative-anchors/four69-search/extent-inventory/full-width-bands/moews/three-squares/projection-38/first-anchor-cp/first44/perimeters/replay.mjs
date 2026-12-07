import assert from "node:assert/strict";
import fs from "node:fs";
import {completeFrame} from "./complete-frame.mjs";
import {searchWalls, orderedWalls, exchangePairs, exchangedWalls, eligibleExchanges} from "./wall-families.mjs";

const read = file => JSON.parse(fs.readFileSync(new URL(file, import.meta.url), "utf8"));
const reference = read("../first-99-missing-44.json");
const receipt = read("census.json");
const hint = reference.boards[2];
const labels = hint.map(t => t[0]).concat(reference.missing);
const initial = receipt.originalWalls;

function cellCheck(side, rows, keys) {
  const grid = new Uint8Array(side * side);
  assert.deepEqual(rows.map(t => t[0]).sort((a,b) => a-b), [...keys].sort((a,b) => a-b));
  for (const [k,x,y,w,h] of rows) {
    assert(Math.min(w,h) === k && Math.max(w,h) === k + 1);
    assert(x >= 0 && y >= 0 && x + w <= side && y + h <= side);
    for (let j = y; j < y + h; j++) {
      for (let i = x; i < x + w; i++) assert.equal(grid[j * side + i]++, 0);
    }
  }
  assert(grid.every(v => v === 1));
}
for (const c of receipt.controls) {
  const i = reference.sideLengths.indexOf(c.side), known = reference.boards[i];
  const keys = known.map(t => t[0]), fixed = new Set(c.pinned);
  const r = completeFrame(c.side, keys, known.filter(t => fixed.has(t[0])), 50000, known);
  assert(r.answer && !r.cutoff);
  assert.equal(r.nodes, c.nodes);
  cellCheck(c.side, r.answer, keys);
}

function verify(walls, limit, expected) {
  const z = searchWalls(walls, 376, labels, hint, limit);
  if (z.answer) cellCheck(376, z.answer, labels);
  assert.equal(z.answer, null);
  assert.deepEqual([z.checked, z.nodes, z.unresolved.length, z.maxNodes], expected);
}

for (const [ordinal, count, nodes, capped, maximum] of receipt.orderCases) {
  verify(orderedWalls(initial, ordinal), 6000, [count, nodes, capped, maximum]);
}
const pairs = exchangePairs(initial, labels);
const list = [...eligibleExchanges(initial, pairs, 376)];
assert.deepEqual(list, receipt.exchangeCases.map(row => row.slice(0, 2)));
for (const [a,b,count,nodes,maximum,capped] of receipt.exchangeCases) {
  verify(exchangedWalls(initial, pairs, [a,b]), 12000, [count, nodes, capped, maximum]);
}
console.log(JSON.stringify(receipt.totals));
