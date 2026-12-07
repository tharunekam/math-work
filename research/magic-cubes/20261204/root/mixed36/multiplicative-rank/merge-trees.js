"use strict";

const assert = require("node:assert/strict");

// Build all ranked binary mergers of the six p-adic vertex clusters.
// Simultaneous mergers are obtained by coalescing arbitrary neighboring levels.
const orders = new Set();
const edges = Array.from({length:9}, (_,k) => [Math.floor(k/3), 3+k%3]);
function finish(labels) {
  for (let cuts = 0; cuts < 16; cuts++) {
    let level = 0;
    const rank = [0];
    for (let j = 0; j < 4; j++) {
      if ((cuts >>> j) & 1) level++;
      rank.push(level);
    }
    const values = labels.map(k => rank[4-k]);
    const levels = [...new Set(values)].sort((x,y) => x-y);
    orders.add(values.map(x => levels.indexOf(x)).join(""));
  }
}
function merge(clusters, labels, step) {
  if (clusters.length === 1) { finish(labels); return; }
  for (let i = 0; i < clusters.length; i++) for (let j = i+1; j < clusters.length; j++) {
    const a = clusters[i], b = clusters[j];
    const next = labels.slice();
    edges.forEach(([u,v],k) => {
      if (((a >> u & 1) && (b >> v & 1)) || ((b >> u & 1) && (a >> v & 1))) next[k] = step;
    });
    merge([...clusters.filter((_,k) => k !== i && k !== j), a|b], next, step+1);
  }
}
merge([1,2,4,8,16,32], Array(9).fill(-1), 0);

const directions = [];
for (let t = 0; t < 2; t++) for (let i = 0; i < 3; i++) for (let j = i+1; j < 3; j++) {
  directions.push([0,1,2].map(k => t ? [3*k+i,3*k+j] : [3*i+k,3*j+k]));
}
const filtered = [...orders].map(v => [...v].map(Number)).filter(v => {
  for (const triples of directions) {
    let tie = null, minimum = null;
    for (const [i,j] of triples) {
      if (v[i] === v[j]) {
        if (tie !== null) return false;
        tie = v[i];
      } else {
        const m = Math.min(v[i],v[j]);
        if (minimum !== null && m !== minimum) return false;
        minimum = m;
      }
    }
    if (tie !== null && tie > minimum) return false;
  }
  return true;
});
const rows = new Set(["023011032","024011032","023011042"]);
const cols = new Set(["000213312","000214312","000213412"]);
const survivors = [];
for (const u of filtered) for (const v of filtered) {
  if (new Set(u.map((x,k) => 8*x+v[k])).size !== 9) continue;
  let ok = true;
  for (let k = 0; k < 9; k++) {
    for (const l of [k<6 ? k+3 : -1,k%3<2 ? k+1 : -1]) {
      if (l >= 0 && u[k] >= u[l] && v[k] >= v[l]) ok = false;
    }
  }
  if (!ok) continue;
  const [a,b] = [u.join(""), v.join("")];
  assert.ok((rows.has(a) && cols.has(b)) || (cols.has(a) && rows.has(b)));
  survivors.push([a,b]);
}
survivors.sort((a,b) => a.join("/").localeCompare(b.join("/"),"en"));
assert.deepEqual([orders.size, filtered.length, survivors.length], [4207,582,18]);
console.log(JSON.stringify({weakOrders:orders.size, singlePrime:filtered.length,
  joint:survivors.length, survivors}, null, 2));
