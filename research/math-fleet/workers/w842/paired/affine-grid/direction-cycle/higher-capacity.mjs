import assert from "node:assert/strict";
import {capacityModel} from "./matching347.mjs";

// Each grid maps the 81 labels to row + 9 * column. These five tables come
// from the F9 direction matching in matching347.mjs. The pair audit below
// checks the exact property needed by the collision bound.
const grids = [
  [0,1,2,3,4,5,6,7,8,11,9,10,14,12,13,17,15,16,19,20,18,22,23,21,25,26,24,33,34,35,27,28,29,30,31,32,44,42,43,38,36,37,41,39,40,52,53,51,46,47,45,49,50,48,57,58,59,60,61,62,54,55,56,68,66,67,71,69,70,65,63,64,76,77,75,79,80,78,73,74,72],
  [0,53,67,79,12,29,41,55,24,52,66,2,14,28,78,54,26,40,68,1,51,27,80,13,25,39,56,76,9,35,38,61,21,6,50,64,11,34,75,60,23,37,49,63,8,33,77,10,22,36,62,65,7,48,44,58,18,3,47,70,73,15,32,57,20,43,46,69,5,17,31,72,19,42,59,71,4,45,30,74,16],
  [0,34,59,22,47,78,17,39,64,44,66,10,27,61,5,49,74,24,76,20,51,71,12,37,54,7,32,52,77,18,38,69,13,30,55,8,57,1,35,79,23,45,65,15,40,11,42,67,3,28,62,25,50,72,68,9,43,60,4,29,73,26,48,19,53,75,14,36,70,6,31,56,33,58,2,46,80,21,41,63,16],
  [0,20,10,60,80,70,30,50,40,44,34,51,14,4,21,65,55,72,76,66,59,46,36,29,25,15,8,52,42,35,22,12,5,73,63,56,57,77,67,27,47,37,6,26,16,11,1,18,71,61,78,41,31,48,68,58,75,38,28,45,17,7,24,19,9,2,79,69,62,49,39,32,33,53,43,3,23,13,54,74,64],
  [0,37,74,48,58,14,69,25,35,9,46,56,30,67,23,78,7,44,18,28,65,39,76,5,60,16,53,27,64,20,75,4,41,15,52,62,36,73,2,57,13,50,24,34,71,45,55,11,66,22,32,6,43,80,54,10,47,21,31,68,42,79,8,63,19,29,3,40,77,51,61,17,72,1,38,12,49,59,33,70,26],
];

function auditGrids() {
  for (const grid of grids) {
    assert.equal(grid.length, 81);
    assert.equal(new Set(grid).size, 81);
    assert.ok(grid.every(index => Number.isInteger(index) && index >= 0 && index < 81));
  }
  let labelPairs = 0;
  for (let first = 0; first < 81; first++) {
    for (let second = first + 1; second < 81; second++) {
      let collisions = 0;
      for (const grid of grids) {
        collisions += Number(grid[first] % 9 === grid[second] % 9);
        collisions += Number(Math.floor(grid[first] / 9) === Math.floor(grid[second] / 9));
      }
      assert.equal(collisions, 1);
      labelPairs++;
    }
  }
  return {grids: grids.length, positions: grids.length * 81, labelPairs};
}

function bestSingle(order, prior) {
  let best = prior;
  for (let labels = 1; labels <= 81 && 2 * labels <= order; labels++) {
    const extra = order - 2 * labels;
    for (let full = 0; full <= 5 && 18 * full <= extra; full++) {
      const partial = full < 5 ? Math.min(extra - 18 * full, 17) : 0;
      const cells = full * labels + Math.min(labels, Math.floor(partial * partial / 4));
      if (cells > best.cells) {
        best = {type: "field9", order, cells, labels, full, partial};
      }
    }
  }
  return best;
}

// Reconstruct the same label subset in every complete layer and the final
// rectangle. Check the four finite support edges for every retained cell.
function auditNineComponent(component) {
  const {order, cells, labels, full, partial} = component;
  const rows = Math.floor(partial / 2);
  const columns = partial - rows;
  const inside = [];
  const outside = [];
  if (partial > 0) {
    const grid = grids[full];
    for (let label = 0; label < 81; label++) {
      const position = grid[label];
      const inRectangle = position % 9 < rows && Math.floor(position / 9) < columns;
      (inRectangle ? inside : outside).push(label);
    }
  } else {
    for (let label = 0; label < 81; label++) outside.push(label);
  }
  const selected = [...inside, ...outside].slice(0, labels);
  const usedEdges = new Set();
  const edge = (first, second) => {
    assert.ok(first >= 0 && first < 2 * labels && second >= 2 * labels && second < order);
    const key = first * order + second;
    assert.ok(!usedEdges.has(key));
    usedEdges.add(key);
  };
  const append = (labelIndex, left, right) => {
    edge(2 * labelIndex, left);
    edge(2 * labelIndex + 1, right);
    edge(2 * labelIndex, right);
    edge(2 * labelIndex + 1, left);
  };
  for (let layer = 0; layer < full; layer++) {
    const offset = 2 * labels + 18 * layer;
    for (let i = 0; i < selected.length; i++) {
      const position = grids[layer][selected[i]];
      append(i, offset + position % 9, offset + 9 + Math.floor(position / 9));
    }
  }
  const offset = 2 * labels + 18 * full;
  if (partial > 0) {
    for (let i = 0; i < selected.length; i++) {
      const position = grids[full][selected[i]];
      const row = position % 9;
      const column = Math.floor(position / 9);
      if (row < rows && column < columns) append(i, offset + row, offset + rows + column);
    }
  }
  assert.ok(offset + partial <= order);
  assert.equal(usedEdges.size, 4 * cells);
  return {cells, edges: usedEdges.size, anchors: offset + partial};
}

export function higherCapacity() {
  const prior = capacityModel();
  const base = 223;
  const lastOrder = 2 * base - 1;
  const cutoff = (base - 2) * (base - 3) / 2;
  const single = prior.single.slice(0, lastOrder + 1).map((entry, order) =>
    bestSingle(order, entry));
  const capacity = single.map((component, order) => {
    let best = {cells: component.cells, parts: [order]};
    for (let left = 1; 2 * left <= order; left++) {
      const cells = single[left].cells + single[order - left].cells;
      if (cells > best.cells) best = {cells, parts: [left, order - left]};
    }
    assert.equal(best.parts.reduce((sum, part) => sum + part, 0), order);
    assert.equal(best.parts.reduce((sum, part) => sum + single[part].cells, 0), best.cells);
    return best;
  });
  assert.equal(capacity[base - 1].cells, 332);
  assert.ok(2 * capacity[base - 1].cells >= 3 * (base - 1) - 6);
  const excess = capacity.slice(base).map((entry, i) => 2 * entry.cells - 3 * (base + i));
  const minimumExcess = Math.min(...excess);
  assert.equal(minimumExcess, 0);

  const attained = new Uint8Array(cutoff + 1);
  for (let order = 0; order <= lastOrder; order++) {
    for (let cells = 0; cells <= capacity[order].cells; cells++) {
      const total = order * (order - 1) / 2 - 2 * cells;
      if (total >= 0 && total <= cutoff) attained[total] = 1;
    }
  }
  const missing = [];
  for (let total = 347; total <= cutoff; total++) {
    if (!attained[total]) missing.push(total);
  }
  assert.equal(missing.length, 3369);
  assert.equal(missing.at(-1), 22159);
  return {base, lastOrder, cutoff, single, capacity, minimumExcess, missing};
}

export function auditHigherCapacity(model = higherCapacity()) {
  const gridAudit = auditGrids();
  const geometries = new Map();
  for (const component of model.single) {
    if (component.type !== "field9") continue;
    const key = JSON.stringify([component.labels, component.full, component.partial]);
    if (!geometries.has(key)) geometries.set(key, component);
  }
  let cells = 0;
  let supportEdges = 0;
  let maximumUsedAnchors = 0;
  for (const component of geometries.values()) {
    const audit = auditNineComponent(component);
    cells += audit.cells;
    supportEdges += audit.edges;
    maximumUsedAnchors = Math.max(maximumUsedAnchors, audit.anchors);
  }
  return {...gridAudit, newGeometries: geometries.size, cells, supportEdges, maximumUsedAnchors};
}
