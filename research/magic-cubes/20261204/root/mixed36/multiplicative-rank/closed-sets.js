"use strict";

// Run with Node.js. All labels are order ranks, independent of numerical exponents.
const assert = require("node:assert/strict");
const edges = Array.from({ length: 9 }, (_, k) => [Math.floor(k / 3), 3 + k % 3]);
const directions = [];
for (const transpose of [false, true]) {
  for (const [i, j] of [[0, 1], [0, 2], [1, 2]]) {
    directions.push([0, 1, 2].map(k => transpose ? [3*k+i, 3*k+j] : [3*i+k, 3*j+k]));
  }
}
const adjacent = [0, 2, 3, 5].flatMap(i => directions[i]);

function isClosed(mask) {
  let components = [0, 1, 2, 3, 4, 5];
  edges.forEach(([i, j], k) => {
    if ((mask >>> k) & 1) {
      const left = components[i], right = components[j];
      components = components.map(x => x === right ? left : x);
    }
  });
  return edges.every(([i, j], k) =>
    (components[i] === components[j]) === Boolean((mask >>> k) & 1));
}

function consistent(labels) {
  return directions.every(pairs => {
    const ties = [], smaller = [];
    for (const [i, j] of pairs) {
      if (labels[i] === labels[j]) ties.push(labels[i]);
      else smaller.push(Math.min(labels[i], labels[j]));
    }
    return ties.length <= 1 && smaller.every(x => x === smaller[0]) &&
      ties.every(x => x <= smaller[0]);
  });
}

const closed = Array.from({ length: 512 }, (_, i) => i).filter(isClosed);
const accepted = [];
let weakOrders = 0;
function enumerate(mask, level, labels) {
  if (mask === 0) {
    weakOrders++;
    if (consistent(labels)) accepted.push(labels);
    return;
  }
  for (const next of closed) {
    if (next === mask || (next & mask) !== next) continue;
    const removed = mask ^ next;
    enumerate(next, level + 1, labels.map((v,k) => ((removed >>> k) & 1) ? level : v));
  }
}
enumerate(511, 0, Array(9).fill(-1));

function joint(left, right) {
  if (new Set(left.map((x,k) => x + "," + right[k])).size !== 9) return false;
  return adjacent.every(([i,j]) => left[i] < left[j] || right[i] < right[j]);
}
const survivors = [];
for (const left of accepted) for (const right of accepted) {
  if (joint(left, right)) survivors.push([left.join(""), right.join("")]);
}
const row = ["023011032", "024011032", "023011042"];
const column = ["000213312", "000214312", "000213412"];
const expected = [];
for (const u of row) for (const v of column) expected.push([u,v], [v,u]);
const byText = (u,v) => u.join("/").localeCompare(v.join("/"), "en");
survivors.sort(byText);
assert.deepEqual(survivors, expected.sort(byText));
assert.deepEqual([closed.length, weakOrders, accepted.length, survivors.length],
                 [128, 4207, 582, 18]);
console.log(JSON.stringify({ closedSets: closed.length, weakOrders, singlePrime: accepted.length,
  joint: survivors.length, survivors }, null, 2));
