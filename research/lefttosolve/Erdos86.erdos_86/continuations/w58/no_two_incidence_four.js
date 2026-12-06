// Run with node no_two_incidence_four.js. The certificate is the mask and cycle below.
"use strict";
const dimension = 5;
const order = 2 ** dimension;
const mask = 0x8b03401301c128008d92n;
const cycle = [0, 8, 9, 25, 27, 11, 15, 31, 30, 22, 23, 21, 20, 16, 0];

function check(condition, message) {
  if (!condition) throw new Error(message);
}

// The i-block is addressed by the other four bits, in their original order.
function retained(vertex, axis) {
  const low = (1 << axis) - 1;
  const compressed = (vertex & low) | ((vertex >> (axis + 1)) << axis);
  return Number((mask >> BigInt(16 * axis + compressed)) & 1n);
}

const directionCounts = Array(dimension).fill(0);
const faceCounts = Array(5).fill(0);
const emptyIncidence = Array(order).fill(0);
for (let x = 0; x < order; x++) {
  for (let i = 0; i < dimension; i++) {
    if (x & (1 << i)) continue;
    directionCounts[i] += retained(x, i);
    for (let j = i + 1; j < dimension; j++) {
      if (x & (1 << j)) continue;
      const xi = x ^ (1 << i);
      const xj = x ^ (1 << j);
      const n = retained(x, i) + retained(x, j) + retained(xi, j) + retained(xj, i);
      faceCounts[n]++;
      if (n === 0) for (const v of [x, xi, xj, xi ^ (1 << j)]) emptyIncidence[v]++;
    }
  }
}

check(new Set(cycle.slice(1)).size === cycle.length - 1 && cycle[0] === cycle.at(-1),
  "the asserted closed walk must be a simple cycle");
let sign = 1;
for (let j = 1; j < cycle.length; j++) {
  const x = cycle[j - 1];
  const diff = x ^ cycle[j];
  check(diff > 0 && (diff & (diff - 1)) === 0, "consecutive vertices must be adjacent");
  const i = Math.log2(diff);
  check(retained(x, i) === 1, "every cycle edge must be present");
  // Clifford sign of the i-edge equals (-1) to the number of occupied lower bits.
  for (let v = x & (diff - 1); v; v &= v - 1) sign = -sign;
}
const incidenceHistogram = Array(Math.max(...emptyIncidence) + 1).fill(0);
for (const n of emptyIncidence) incidenceHistogram[n]++;
check(sign === -1, "cycle obstructs switching all retained edges positive");
check(directionCounts.join() === "7,2,4,4,6", "direction totals");
check(faceCounts.join() === "16,50,0,14,0", "all 80 square occupancies");
check(incidenceHistogram.join() === "4,8,10,4,6", "all 32 vertex incidences");
console.log(JSON.stringify({dimension, mask: mask.toString(16), cycle, sign,
  directionCounts, faceCounts, incidenceHistogram}, null, 2));
