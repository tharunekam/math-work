// Apply explicit, independently cell-verified rectangle dissections recursively
// to the complete positive square census through order eleven.
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { loadRecipes, refineSquare, validateRectangle } from "./raw_rectangle_recipes.mjs";

export function closeSquares(roots, recipes) {
  const known = new Map();
  const rounds = [];
  let queue = [];
  for (const b of roots) {
    const mask = BigInt("0x" + b.mask);
    if (known.has(mask)) continue;
    validateRectangle(b.side, b.side, mask, b.tiles);
    known.set(mask, {root: b, side: b.side});
    queue.push(mask);
  }
  const options = [...recipes].map(([k, m]) => [1n << BigInt(k - 1), k, [...m.values()]]);
  while (queue.length) {
    const next = [];
    let attempted = 0, disjoint = 0;
    for (const old of queue) {
      for (const [bit, k, children] of options) {
        if (!(old & bit)) continue;
        const rest = old ^ bit;
        for (const child of children) {
          attempted++;
          if (rest & child.mask) continue;
          disjoint++;
          const mask = rest | child.mask;
          if (known.has(mask)) continue;
          known.set(mask, {old, k, child, side: known.get(old).side});
          next.push(mask);
        }
      }
    }
    rounds.push({input: queue.length, attempted, disjoint, added: next.length});
    queue = next;
  }
  function geometry(mask) {
    const record = known.get(mask);
    if (!record) throw Error("unknown square");
    if (record.root) return record.root.tiles;
    const tiles = refineSquare(geometry(record.old), record.k, record.child);
    validateRectangle(record.side, record.side, mask, tiles);
    return tiles;
  }
  return {known, rounds, geometry};
}

export function rootData() {
  const data = path => JSON.parse(readFileSync(new URL(path, import.meta.url), "utf8"));
  const sources = [];
  for (let order = 7; order <= 10; order++)
    sources.push(...data("./raw-oblong-global-order-" + order + ".json").positives);
  for (let levels = 4; levels <= 12; levels++)
    sources.push(...data("./raw-oblong-order11-levels-" + levels + ".json").positives);
  return sources;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const {byParent, tests, cells} = loadRecipes();
  const {known, rounds, geometry} = closeSquares(rootData(), byParent);
  const hashes = process.argv.slice(2);
  console.log(JSON.stringify({tests, cells, positive: known.size, rounds}));
  for (const hex of hashes) {
    const mask = BigInt("0x" + hex);
    console.log(JSON.stringify({mask: hex, side: known.get(mask).side, tiles: geometry(mask)}));
  }
}
