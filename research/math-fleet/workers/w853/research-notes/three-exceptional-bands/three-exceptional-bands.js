"use strict";

const maxDegree = 6;
const maxUnion = 2 * maxDegree;
const powers = maxDegree + 1;
const index = (degree, middlePower, topPower, union) =>
  ((degree * powers + middlePower) * powers + topPower) * (maxUnion + 1) + union;

function choose(n, k) {
  if (k < 0 || k > n) return 0;
  let result = 1;
  for (let i = 1; i <= k; i++) result = result * (n - i + 1) / i;
  return result;
}

function popcount(mask) {
  let count = 0;
  while (mask) { count++; mask &= mask - 1; }
  return count;
}

function capacity(edges) {
  const vertices = [...new Set(edges.flatMap(([left, right]) => [left, right]))];
  if (vertices.length > 28) throw Error("bitset capacity");
  const label = new Map(vertices.map((v, i) => [v, i]));
  const neighbors = vertices.map(() => []);
  for (const [a, b, color] of edges) {
    const i = label.get(a), j = label.get(b);
    neighbors[i].push([j, color]);
    neighbors[j].push([i, color]);
  }

  const placements = new Map();
  function enumerate(row, rows, cols, degree, top, middle) {
    if (row === vertices.length || degree === maxDegree) {
      const key = [degree, top, middle, popcount(rows | cols)].join(",");
      placements.set(key, (placements.get(key) || 0) + 1);
      return;
    }
    enumerate(row + 1, rows, cols, degree, top, middle);
    for (const [col, color] of neighbors[row]) {
      if (cols & (1 << col)) continue;
      enumerate(row + 1, rows | (1 << row), cols | (1 << col), degree + 1,
        top + Number(color === 1), middle + Number(color === 2));
    }
  }
  enumerate(0, 0, 0, 0, 0, 0);

  const counts = new Float64Array(powers ** 3 * (maxUnion + 1));
  for (const [key, multiplicity] of placements) {
    const [degree, top, middle, union] = key.split(",").map(Number);
    for (let q = 0; q <= top; q++) {
      for (let p = 0; p <= top + middle - q; p++) {
        const slot = index(degree, p, q, union);
        counts[slot] += multiplicity * choose(top, q) * choose(top + middle - q, p);
        if (!Number.isSafeInteger(counts[slot])) throw Error("inexact count");
      }
    }
  }
  return counts;
}

function checkTails(candidate, natural, example) {
  for (let degree = 0; degree <= maxDegree; degree++) {
    for (let p = 0; p <= degree; p++) {
      for (let q = 0; q <= degree - p; q++) {
        let difference = 0;
        for (let union = maxUnion; union >= 0; union--) {
          const slot = index(degree, p, q, union);
          difference += candidate[slot] - natural[slot];
          if (!Number.isSafeInteger(difference) || difference < 0)
            throw Error(JSON.stringify({example, degree, p, q, union, difference}));
        }
      }
    }
  }
}

function band(size, order, color) {
  return Array.from({length:size}, (_, i) => [i, i + order - size, color]);
}
function tail(sizes, order) {
  return sizes.flatMap((size, i) => band(size, order, i + 1));
}
function graphKey(edges) {
  const labels = new Map();
  function rename(v) {
    if (!labels.has(v)) labels.set(v, labels.size);
    return labels.get(v);
  }
  return edges.map(([a, b, color]) => [rename(a), rename(b), color].join(",")).join(";");
}

function selectEdges(sizes, order, generic = false) {
  const edges = [], used = new Set();
  for (const [i, size] of sizes.entries()) {
    if (edges.length === maxDegree) break;
    const color = i + 1;
    if (generic && size === 21) {
      // A fixed distance meets at most two edges at any previously used vertex.
      while (edges.length < maxDegree) {
        const fresh = 100 + 2 * edges.length;
        edges.push([fresh, fresh + 1, color]);
      }
      break;
    }
    const pool = band(size, order, color);
    const needed = Math.min(size, maxDegree - edges.length), added = [];
    for (const e of pool) {
      if (added.length === needed) break;
      if (used.has(e[0]) || used.has(e[1])) continue;
      used.add(e[0]); used.add(e[1]); added.push(e);
    }
    for (const e of pool) {
      if (added.length === needed) break;
      if (!added.includes(e)) added.push(e);
    }
    for (const e of added) {
      edges.push(e); used.add(e[0]); used.add(e[1]);
    }
  }
  if (edges.length !== maxDegree) throw Error("incomplete candidate");
  return edges;
}

function auditAll() {
  const natural = capacity(tail([1,2,3], 40)), checked = new Set();
  let small = 0, finite = 0, generic = 0, shapeChecks = 0;
  for (let order = 4; order <= 40; order++) {
    const invariant = order === 40, full = order <= 6;
    const limit = invariant ? 21 : order - 1;
    const reference = full ? capacity(tail([1,2,3], order)) : natural;
    for (let a = 1; a <= limit; a++) for (let b = 1; b <= limit; b++) {
      if (a === b && !(invariant && a === 21)) continue;
      for (let c = 1; c <= limit; c++) {
        if ((a === c || b === c) && !(invariant && c === 21)) continue;
        const sizes = [a,b,c];
        const edges = full ? tail(sizes, order) : selectEdges(sizes, order, invariant);
        const key = graphKey(edges);
        if (full || !checked.has(key)) {
          checkTails(capacity(edges), reference, [order, ...sizes]);
          if (!full) checked.add(key);
          shapeChecks++;
        }
        if (full) small++; else if (invariant) generic++; else finite++;
      }
    }
  }
  return {order4Through6FullGraphs:small, order7Through39:finite,
    order40AndUpTypes:generic, distinctSixEdgeRepresentations:checked.size,
    shapeChecks, largestOrderOfContribution:maxDegree, unresolved:0};
}

module.exports = {capacity, tail, auditAll};
if (require.main === module) console.log(JSON.stringify(auditAll(), null, 2));
