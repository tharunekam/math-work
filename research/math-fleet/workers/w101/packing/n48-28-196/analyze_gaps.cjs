"use strict";

/** Necessary relocations for completing a fixed integral oblong packing. */
function analyzeGaps(tiles, side, pieces) {
  const grid = new Int16Array(side * side);
  const seen = new Set();
  const allowed = new Set(tiles);
  for (const {k, x, y, width, height} of pieces) {
    if (![k, x, y, width, height].every(Number.isSafeInteger) || !allowed.has(k) ||
        seen.has(k) || k < 1 || Math.min(width, height) !== k ||
        Math.max(width, height) !== k + 1 || x < 0 || y < 0 ||
        x + width > side || y + height > side) throw Error("Invalid tile");
    seen.add(k);
    for (let row = y; row < y + height; row++) {
      for (let column = x; column < x + width; column++) {
        const cell = row * side + column;
        if (grid[cell]) throw Error("Overlapping tiles");
        grid[cell] = k;
      }
    }
  }

  const components = [];
  const steps = [[1, 0], [-1, 0], [0, 1], [0, -1]];
  for (let start = 0; start < grid.length; start++) {
    if (grid[start]) continue;
    const tag = -(components.length + 1);
    const cells = [start];
    const neighbors = new Set();
    grid[start] = tag;
    for (let cursor = 0; cursor < cells.length; cursor++) {
      const cell = cells[cursor];
      const x = cell % side, y = Math.floor(cell / side);
      for (const [dx, dy] of steps) {
        const xx = x + dx, yy = y + dy;
        if (xx < 0 || yy < 0 || xx >= side || yy >= side) continue;
        const next = yy * side + xx;
        if (grid[next] === 0) {
          grid[next] = tag;
          cells.push(next);
        } else if (grid[next] > 0) {
          neighbors.add(grid[next]);
        }
      }
    }

    const fitting = [];
    for (const k of tiles) {
      if (k * (k + 1) > cells.length) continue;
      let found = false;
      for (const cell of cells) {
        const x = cell % side, y = Math.floor(cell / side);
        for (const [w, h] of [[k, k + 1], [k + 1, k]]) {
          if (x + w > side || y + h > side) continue;
          let fits = true;
          for (let row = y; row < y + h && fits; row++) {
            for (let col = x; col < x + w; col++) {
              if (grid[row * side + col] !== tag) { fits = false; break; }
            }
          }
          if (fits) { found = true; break; }
        }
        if (found) break;
      }
      if (found) fitting.push(k);
    }
    // Every tile filling an isolated component fits inside it in some orientation.
    // Count each distinct inventory label at most once in the subset sum.
    let attainable = 1n;
    const limit = (1n << BigInt(cells.length + 1)) - 1n;
    for (const k of fitting) {
      attainable = (attainable | (attainable << BigInt(k * (k + 1)))) & limit;
    }
    components.push({first_cell: [start % side, Math.floor(start / side)], area: cells.length,
      fitting_labels: fitting, area_possible: ((attainable >> BigInt(cells.length)) & 1n) === 1n,
      neighboring_labels: [...neighbors].sort((a, b) => a - b)});
  }
  return components;
}

function minimumContactSet(components) {
  const constraints = components.filter(gap => !gap.area_possible)
    .map(gap => gap.neighboring_labels.slice()).sort((a, b) => a.length - b.length);
  if (constraints.some(row => !row.length)) return {impossible: true, lower_bound: null};
  const minimal = [];
  for (const row of constraints) {
    if (!minimal.some(other => other.every(k => row.includes(k)))) minimal.push(row);
  }
  let best = [...new Set(minimal.flat())];
  let nodes = 0;
  function visit(remaining, chosen) {
    nodes++;
    if (chosen.length >= best.length) return;
    if (!remaining.length) { best = chosen.slice(); return; }
    // Pairwise disjoint constraints require different moved labels.
    const disjoint = new Set();
    let bound = 0;
    for (const row of remaining) {
      if (row.every(k => !disjoint.has(k))) {
        row.forEach(k => disjoint.add(k));
        bound++;
      }
    }
    if (chosen.length + bound >= best.length) return;
    const branches = remaining[0].map(k =>
      ({k, rest: remaining.filter(row => !row.includes(k))})).sort((a, b) => a.rest.length - b.rest.length);
    for (const {k, rest} of branches) visit(rest, [...chosen, k]);
  }
  visit(minimal, []);
  return {impossible: false, lower_bound: best.length, minimum_hitting_set: best,
    minimal_constraints: minimal, search_nodes: nodes};
}

function verifyContactMinimum(components, expected) {
  const gaps = components.filter(gap => !gap.area_possible);
  if (gaps.length > 20 || gaps.some(gap => !gap.neighboring_labels.length)) return null;
  const covers = new Map();
  gaps.forEach((gap, i) => {
    for (const k of gap.neighboring_labels) covers.set(k, (covers.get(k) || 0) | (1 << i));
  });
  const full = (1 << gaps.length) - 1;
  let costs = new Uint8Array(full + 1).fill(255);
  costs[0] = 0;
  for (const cover of covers.values()) {
    const next = costs.slice();
    for (let mask = 0; mask <= full; mask++) {
      if (costs[mask] < 255) next[mask | cover] = Math.min(next[mask | cover], costs[mask] + 1);
    }
    costs = next;
  }
  if (costs[full] !== expected) throw Error("Independent contact bound mismatch");
  return costs[full];
}

function analyze(tiles, side, pieces) {
  if (tiles.some(k => !Number.isSafeInteger(k) || k < 1) ||
      new Set(tiles).size !== tiles.length) throw Error("Input labels must be distinct");
  const components = analyzeGaps(tiles, side, pieces);
  const contact = minimumContactSet(components);
  contact.independent_subset_dp = verifyContactMinimum(components, contact.lower_bound);
  return {tiles, side, components, contact};
}

function controls() {
  const frozen = analyze([2, 5], 6, [{k: 5, x: 0, y: 0, width: 5, height: 6}]);
  if (frozen.components.length !== 1 || frozen.contact.lower_bound !== 1) throw Error("Narrow-gap control");
  const positive = analyze([1, 2], 3, [{k: 2, x: 0, y: 0, width: 2, height: 3}]);
  if (positive.components[0].fitting_labels.join() !== "1" || positive.components[0].area_possible) {
    throw Error("Unique-label subset-sum control");
  }
  const known = [[9, 0, 0, 9, 10], [7, 9, 0, 7, 8], [2, 9, 8, 3, 2],
    [4, 12, 8, 4, 5], [6, 0, 10, 7, 6], [5, 7, 10, 5, 6], [3, 12, 13, 4, 3]];
  const pieces = known.map(([k, x, y, width, height]) => ({k, x, y, width, height}));
  for (const omitted of known.map(row => row[0])) {
    const r = analyze(pieces.map(p => p.k), 16, pieces.filter(p => p.k !== omitted));
    if (r.components.length !== 1 || !r.components[0].area_possible || r.contact.lower_bound !== 0) {
      throw Error("Known repair control " + omitted);
    }
  }
  return {narrow_gap: true, unique_label_area: true, known_single_tile_repairs: 7};
}

module.exports = {analyze, controls, minimumContactSet};
if (require.main === module) {
  const fs = require("node:fs");
  const [input, output] = process.argv.slice(2);
  if (!input || !output) throw Error("Usage: node analyze_gaps.cjs INPUT.json OUTPUT.json");
  const data = JSON.parse(fs.readFileSync(input, "utf8"));
  const results = data.results.map(row => ({first_mask: row.first_mask,
    ...analyze(row.tiles, row.side, row.pieces)}));
  fs.writeFileSync(output, JSON.stringify({controls: controls(), results}, null, 2) + "\n");
}
