import {readFileSync} from "node:fs";

const read = file => JSON.parse(readFileSync(new URL(file, import.meta.url), "utf8"));
const inputs = read("./two-boards-with-208.json");
const candidate = read("./near-packing-63-panel.json");
const base = inputs.find(input => input.prefix === candidate.prefix);
const boards = [...base.fixed, {side: candidate.square, placements: candidate.placements}];
const seen = new Set();
const coverage = boards.map(({side, placements}) => {
  const cells = new Uint8Array(side * side);
  for (const [k, x, y, w, h] of placements) {
    if (seen.has(k) || k < 1 || k > base.prefix || Math.min(w,h) !== k || Math.max(w,h) !== k+1) throw Error("Invalid label or orientation");
    if (![k,x,y,w,h].every(Number.isInteger) || x<0 || y<0 || x+w>side || y+h>side) throw Error("Invalid coordinates");
    seen.add(k);
    for (let v = y; v < y+h; v++) {
      for (let u = x; u < x+w; u++) {
        if (cells[v*side+u]++) throw Error("Tile overlap");
      }
    }
  }
  return cells.reduce((n, cell) => n+cell, 0);
});
const missing = Array.from({length:base.prefix}, (_,i) => i+1).filter(k => !seen.has(k));
if (JSON.stringify(missing) !== JSON.stringify([17,26]) || coverage.some((area,i) => area !== boards[i].side ** 2 - (i===2 ? 1008 : 0))) throw Error("Coverage mismatch");
console.log(JSON.stringify({sides:boards.map(v=>v.side), coverage, placed:seen.size, missing}));
