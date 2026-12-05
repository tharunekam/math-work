// From this directory run: node catalogue_anchor_completions.mjs COMPATIBILITY.json ...
// Each compatibility input is a high-order lift receipt whose first column is
// the hexadecimal label mask and whose second column starts with the order.
import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {allLifts} from "./signed_squared_square_lifts.mjs";

const read = path => readFileSync(new URL(path, import.meta.url), "utf8");
const data = path => JSON.parse(read(path));
const anchorRows = data("./n48-seven140-catalogue-completions-through126.json").tests;
const cap = 126;
const byMask = new Map();
function add(hex, order = 0) {
  if (byMask.has(hex)) return;
  const mask = BigInt("0x" + hex);
  byMask.set(hex, {hex, order, mask, maximum: mask.toString(2).length});
}

const finite = data("../r121/finite-square-inventory-masks.json");
const gzip = Buffer.from(finite.gzip_base64, "base64");
if (createHash("sha256").update(gzip).digest("hex") !== finite.compressed_sha256)
  throw new Error("finite atlas SHA-256 mismatch");
let mask = 0n, delta = 0n, shift = 0n;
for (const byte of gunzipSync(gzip)) {
  delta |= BigInt(byte & 127) << shift;
  if (byte & 128) {
    shift += 7n;
    continue;
  }
  mask += delta;
  add(mask.toString(16));
  delta = 0n;
  shift = 0n;
}
if (shift !== 0n || byMask.size !== finite.mask_count)
  throw new Error("incomplete finite atlas");

const perfect = read("./perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
const imperfect = data("./imperfect-squared-layouts-13-20.json").seeds.map(({side,squares}) =>
  [side, squares.map(([s,x,y]) => [s,x,y,s,s])]);
for (const [side, cells] of [...perfect, ...imperfect]) {
  for (const hex of allLifts(side, cells, cap).out?.keys() ?? []) add(hex);
}
for (const hex of Object.keys(data("./rectangular-donor-prefix-covers.json").recipes)) add(hex);
if (byMask.size !== 93132) throw new Error("baseline reconstruction mismatch");
for (const {mask} of anchorRows) add(mask);
const inputs = process.argv.slice(2);
for (const filename of inputs) {
  const {rows} = JSON.parse(readFileSync(filename, "utf8"));
  for (const [hex,[order]] of rows) add(hex,order);
}

function enumerate(anchor) {
  const first = byMask.get(anchor.mask);
  const compatible = [...byMask.values()].filter(row => !(first.mask & row.mask));
  const byOrder = {};
  for (const {order} of compatible) byOrder[order] = (byOrder[order] ?? 0) + 1;
  const allUnions = new Set(), newUnions = new Set(), rootSolutions = [];
  const allResidualCounts = {}, orderAddedResidualCounts = {}, newResiduals = [];
  function search(used, path, candidates, hasNew) {
    const hex = used.toString(16);
    const firstVisit = !allUnions.has(hex);
    const newVisit = hasNew && !newUnions.has(hex);
    if (firstVisit || newVisit) {
      allUnions.add(hex);
      if (newVisit) newUnions.add(hex);
      let area = 0, count = 0;
      const maximum = used.toString(2).length;
      for (let k = 1; k <= maximum; ++k) {
        if (used & (1n << BigInt(k-1))) {
          area += k*(k+1);
          ++count;
        }
      }
      for (let n = maximum; n <= cap; ++n) {
        const prefixArea = n*(n+1)*(n+2)/3;
        if (prefixArea % 4) continue;
        const remaining = ((1n << BigInt(n)) - 1n) ^ used;
        if (remaining === 0n) {
          rootSolutions.push({n, boards: path.map(r => r.hex)});
          continue;
        }
        const side = Math.sqrt(prefixArea - area);
        if (!Number.isInteger(side) || side % 2) continue;
        const remainingCount = n - count;
        if (firstVisit)
          allResidualCounts[remainingCount] = (allResidualCounts[remainingCount] ?? 0) + 1;
        if (newVisit) {
          orderAddedResidualCounts[remainingCount] = (orderAddedResidualCounts[remainingCount] ?? 0) + 1;
          newResiduals.push({n,side,remainingCount,remaining:remaining.toString(16),boards:path.map(r => r.hex)});
        }
      }
    }
    // Separate paths may yield the same union with different available tails.
    // Only statistics are deduplicated: every disjoint clique is explored.
    for (let j = 0; j < candidates.length; ++j) {
      const row = candidates[j];
      const tail = candidates.slice(j+1).filter(candidate => !(candidate.mask & row.mask));
      search(used | row.mask,[...path,row],tail,hasNew || row.order > 0);
    }
  }
  search(first.mask,[first],compatible,false);
  return {anchor:anchor.anchor,mask:anchor.mask,byOrder,unions:allUnions.size,
    addedUnions:newUnions.size,rootSolutions,allResidualCounts,orderAddedResidualCounts,newResiduals};
}
console.log(JSON.stringify({cap,baselineMasks:93132,inputs,rows:anchorRows.map(enumerate)},null,2));
