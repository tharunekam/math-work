import {readFileSync} from "node:fs";
import {fillCornerVacancies} from "./vacancy-corners.mjs";
import {rasterComponents} from "../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/windmill/release-52/verify-releases.mjs";
import {enumerateReleaseSets} from "../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/windmill/release-52/enumerate-cuts.mjs";

function canFillRegion(area, width, height, labels) {
  let sums = 1n;
  const limit = (1n << BigInt(area + 1)) - 1n;
  for (const k of labels) {
    const weight = k * (k + 1);
    if (weight > area || k > Math.min(width, height) || k + 1 > Math.max(width, height)) continue;
    sums = (sums | (sums << BigInt(weight))) & limit;
  }
  return Boolean((sums >> BigInt(area)) & 1n);
}

function candidateRegions(topology, n, mask, available) {
  const {R, links} = topology;
  const open = R.map((_, i) => i >= n || Boolean(mask & (1 << i)));
  const totalArea = available.reduce((t, k) => t + k * (k + 1), 0);
  let remainingArea = totalArea;
  for (let i = 0; i < R.length; i++) {
    if (!open[i]) continue;
    const component = [i];
    open[i] = false;
    let area = 0, left = Infinity, bottom = Infinity, right = 0, top = 0;
    for (let j = 0; j < component.length; j++) {
      const v = component[j], [a, x, y, u, w] = R[v];
      area += a;
      left = Math.min(left, x);
      bottom = Math.min(bottom, y);
      right = Math.max(right, u);
      top = Math.max(top, w);
      for (const neighbor of links[v]) {
        if (open[neighbor]) { open[neighbor] = false; component.push(neighbor); }
      }
    }
    if (area < totalArea && !canFillRegion(area, right - left, top - bottom, available)) return false;
    remainingArea -= area;
  }
  if (remainingArea !== 0) throw Error("The free cells and moving inventory have different areas");
  return true;
}

function fillVacancies(board, side, release, missing, budget) {
  const fullRow = (1n << BigInt(side)) - 1n;
  const occupied = Array(side).fill(0n);
  const fixed = [], moving = [...missing], path = [];
  for (const [i, tile] of board.entries()) {
    if (release & (1 << i)) { moving.push(tile[0]); continue; }
    const [, x, y, w, h] = tile;
    const bits = ((1n << BigInt(w)) - 1n) << BigInt(x);
    for (let row = y; row < y + h; row++) occupied[row] |= bits;
    fixed.push(tile);
  }
  let visits = 0, capped = false, solution = null;
  function search(labels) {
    if (!labels.length) {
      if (occupied.some(row => row !== fullRow)) throw Error("Area or coordinates are inconsistent");
      solution = [...fixed, ...path];
      return true;
    }
    if (++visits > budget) { capped = true; return false; }
    let lowest = 0, highest = side - 1;
    while (occupied[lowest] === fullRow) lowest++;
    while (occupied[highest] === fullRow) highest--;
    let smallest = null;
    // A tile covering the extreme empty cell in an extreme row has that cell at a corner.
    for (const [row, atTop] of [[lowest, false], [highest, true]]) {
      const gaps = fullRow ^ occupied[row];
      const left = (gaps & -gaps).toString(2).length - 1;
      const right = gaps.toString(2).length - 1;
      for (const [column, atRight] of [[left, false], [right, true]]) {
        const possibilities = [];
        for (const [i, k] of labels.entries()) {
          for (let rotation = 0; rotation < 2; rotation++) {
            const w = k + rotation, h = k + 1 - rotation;
            const x = atRight ? column - w + 1 : column;
            const y = atTop ? row - h + 1 : row;
            if (x < 0 || y < 0 || x + w > side || y + h > side) continue;
            const bits = ((1n << BigInt(w)) - 1n) << BigInt(x);
            let free = true;
            for (let v = y; v < y + h; v++) if (occupied[v] & bits) { free = false; break; }
            if (free) possibilities.push([i, [k, x, y, w, h], bits]);
          }
        }
        if (!possibilities.length) return false;
        if (!smallest || possibilities.length < smallest.length) smallest = possibilities;
      }
    }
    for (const [i, tile, bits] of smallest) {
      const [, , y, , h] = tile;
      for (let v = y; v < y + h; v++) occupied[v] |= bits;
      path.push(tile);
      if (search(labels.filter((_, j) => j !== i))) return true;
      path.pop();
      for (let v = y; v < y + h; v++) occupied[v] ^= bits;
      if (capped) return false;
    }
    return false;
  }
  search(moving.sort((a, b) => b - a));
  return {visits, capped, solution};
}

function certifyRepairs(board, side, missing, limit, start = 0, budget = 60000, physical = fillVacancies) {
  const topology = rasterComponents(board, side);
  const allLabels = board.map(t => t[0]).concat(missing);
  const cuts = [];
  for (let i = board.length; i < topology.R.length; i++) {
    const [area, x, y, right, top] = topology.R[i];
    if (!canFillRegion(area, right - x, top - y, allLabels))
      cuts.push({bound: topology.links[i].filter(j => j < board.length)});
  }
  const summary = [];
  let solution = null;
  for (let count = start; count <= limit; count++) {
    let tested = 0, visits = 0, peak = 0, capped = 0;
    const enumeration = enumerateReleaseSets(board.length, cuts, count, bits => {
      if (solution) return;
      const mask = Number(bits), pool = missing.concat(board.filter((_, i) => mask & (1 << i)).map(t => t[0]));
      if (!candidateRegions(topology, board.length, mask, pool)) return;
      tested++;
      const result = physical(board, side, mask, missing, budget);
      visits += result.visits;
      peak = Math.max(peak, result.visits);
      if (result.capped) capped++;
      if (result.solution) solution = {mask, tiles: result.solution};
    });
    summary.push({count, afterHoleCuts: enumeration.configs, tested, visits, peak, capped});
    if (solution) break;
  }
  return {summary, solution};
}

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
const seeds = read("./208-complement-seeds.json");
const panel = read("./near-packing-63-panel.json");
const inputs = seeds.map(s => [s.prefix, s.targetSide, s.partial.tiles, s.partial.missing]);
inputs.push(["63-panel", 200, panel.placements, panel.missing_labels]);
const limit = Number(process.argv[2] ?? 7), start = Number(process.argv[3] ?? 0);
if (!Number.isInteger(limit) || !Number.isInteger(start) || start < 0 || limit < start || limit > 12) throw Error("Invalid release counts");
for (const [name, side, board, missing] of inputs) {
  const allCorners = process.argv.includes("--all-corners");
  const r = certifyRepairs(board, side, missing, limit, start, allCorners ? 8000 : limit > 7 ? 160000 : 60000, allCorners ? fillCornerVacancies : fillVacancies);
  console.log(JSON.stringify({name, ...r}));
}

const original = read("./two-boards-with-208.json")[0].fixed[0];
for (let i = 0; i < 15; i++) {
  let mask = 0;
  for (let j = 0; j < 8; j++) mask |= 1 << ((i * 3 + j * 7) % original.placements.length);
  const control = fillVacancies(original.placements, original.side, mask, [], 100000);
  if (!control.solution || control.capped) throw Error("208-square reconstruction failed");
  const allCorners = fillCornerVacancies(original.placements, original.side, mask, [], 100000);
  if (!allCorners.solution || allCorners.capped) throw Error("Corner reconstruction failed");
}
