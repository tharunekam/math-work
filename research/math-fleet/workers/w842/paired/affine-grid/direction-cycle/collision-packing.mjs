import assert from "node:assert/strict";
import {criticalPatterns, matchingBound} from "./matching34.mjs";

const triangle = n => n * (n - 1) / 2;

// Encode a 0/1 matrix up to row and column permutations. Row permutations
// are tried explicitly. Sorting the resulting column words removes their order.
function matrixKey(width, height, occupied) {
  const rows = [];
  let best;
  function permute(unused) {
    if (unused.length) {
      for (const row of unused) {
        rows.push(row);
        permute(unused.filter(other => other !== row));
        rows.pop();
      }
      return;
    }
    const columns = Array.from({length: height}, (_, col) =>
      rows.reduce((word, row, i) => word +
        (occupied.includes(row * height + col) ? 2 ** i : 0), 0));
    const code = columns.sort((a, b) => a - b).join(",");
    if (best === undefined || code < best) best = code;
  }
  permute(Array.from({length: width}, (_, i) => i));
  return width + "/" + height + "=" + best;
}

function layerMatrices(cells, endpoints, maximumCollisions) {
  const matrices = new Map();
  for (let width = 1; 2 * width <= endpoints; width++) {
    const height = endpoints - width;
    if (width * height < cells) continue;
    const occupied = [];
    const rows = Array(width).fill(0);
    const columns = Array(height).fill(0);
    function record() {
      if (rows.includes(0) || columns.includes(0)) return;
      const collisions = [...rows, ...columns].reduce((count, d) => count + triangle(d), 0);
      if (collisions > maximumCollisions) return;
      const key = matrixKey(width, height, occupied);
      if (matrices.has(key)) return;
      const localDegree = cell => rows[Math.floor(cell / height)] + columns[cell % height] - 2;
      const positions = occupied.slice().sort((a, b) => localDegree(b) - localDegree(a) || a - b);
      const prior = positions.map((cell, i) => positions.slice(0, i).flatMap((other, j) =>
        Math.floor(cell / height) === Math.floor(other / height) ||
        cell % height === other % height ? [j] : []));
      matrices.set(key, {key, positions, prior, degree: positions.map(localDegree)});
    }
    function choose(start, left) {
      if (left === 0) { record(); return; }
      for (let cell = start; cell <= width * height - left; cell++) {
        const row = Math.floor(cell / height), col = cell % height;
        occupied.push(cell);
        rows[row]++;
        columns[col]++;
        choose(cell + 1, left - 1);
        columns[col]--;
        rows[row]--;
        occupied.pop();
      }
    }
    choose(0, cells);
  }
  return [...matrices.values()];
}

// Decide whether the within-layer collision graphs are edge-disjoint on t
// abstract labels. Each occupied matrix position gets a distinct label.
// Future choices depend only on the already used unordered label pairs.
export function packLayers(t, profile) {
  assert.ok(t >= 1 && t <= 30);
  const minimum = profile.reduce((sum, row) => sum + row.collisions, 0);
  const slack = triangle(t) - minimum;
  const types = profile.slice().sort((a, b) => b.cells - a.cells);
  const options = types.map(row => layerMatrices(row.cells, row.endpoints, row.collisions + slack));
  const seen = options.map(() => new Set());
  const neighbors = Array(t).fill(0);
  const degree = Array(t).fill(0);
  const witness = [];
  const allLabels = 2 ** t - 1;

  function extend(layer) {
    if (layer === options.length) return true;
    const key = neighbors.join(",");
    if (seen[layer].has(key)) return false;
    seen[layer].add(key);
    for (const shape of options[layer]) {
      const labels = [];
      function place(index, assigned) {
        if (index === shape.positions.length) {
          const edges = [];
          for (const [i, previous] of shape.prior.entries()) for (const j of previous) {
            const a = labels[i], b = labels[j];
            neighbors[a] |= 1 << b;
            neighbors[b] |= 1 << a;
            degree[a]++;
            degree[b]++;
            edges.push([a, b]);
          }
          witness.push({shape: shape.key, positions: shape.positions, labels: labels.slice()});
          if (extend(layer + 1)) return true;
          witness.pop();
          for (const [a, b] of edges) {
            neighbors[a] ^= 1 << b;
            neighbors[b] ^= 1 << a;
            degree[a]--;
            degree[b]--;
          }
          return false;
        }
        // The first layer may fix the abstract names of all its labels.
        let available = layer === 0 ? 1 << index : allLabels ^ assigned;
        for (const j of shape.prior[index]) available &= ~neighbors[labels[j]];
        while (available) {
          const bit = available & -available;
          available ^= bit;
          const label = 31 - Math.clz32(bit);
          if (degree[label] + shape.degree[index] > t - 1) continue;
          labels.push(label);
          if (place(index + 1, assigned | bit)) return true;
          labels.pop();
        }
        return false;
      }
      if (place(0, 0)) return true;
    }
    return false;
  }
  const found = extend(0);
  return {t, profile: types.map(row => [row.cells, row.endpoints]),
    options: options.map(shapes => shapes.length), nodes: seen.map(s => s.size), found, witness};
}

export function checkTop(order) {
  const bounds = Array.from({length: Math.floor(order / 2) + 1}, (_, t) => matchingBound(order, t));
  const original = Math.max(...bounds);
  const tested = [];
  for (const [t, bound] of bounds.entries()) {
    if (bound < original) continue;
    for (const profile of criticalPatterns(order, t, original)) {
      tested.push(packLayers(t, profile));
    }
  }
  return {order, original, bounds, tested, surviving: tested.filter(row => row.found)};
}
