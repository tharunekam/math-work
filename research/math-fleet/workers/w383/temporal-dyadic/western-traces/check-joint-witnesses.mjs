import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const certificate = JSON.parse(readFileSync(new URL("joint-witnesses.json", import.meta.url)));
function counters(rows, at) {
  const flips = {}, pairs = {};
  for (const [label, offset] of [["center",0],["west1",1],["west3",3],["west6",6]]) {
    flips[label] = pairs[label] = 0;
    for (let t = 0; t + 1 < rows.length; t++) {
      flips[label] += at(rows[t], -offset) ^ at(rows[t+1], -offset);
      pairs[label] += at(rows[t], -offset) & at(rows[t], -offset-1);
    }
  }
  return {flips,pairs};
}
function finiteRows(spec) {
  let row = new Set(spec.sites);
  const rows = [row];
  for (let t = 0; t < spec.N; t++) {
    const next = new Set();
    for (let i = Math.min(...row)-1; i <= Math.max(...row)+1; i++) {
      if (row.has(i-1) !== (row.has(i) || row.has(i+1))) next.add(i);
    }
    rows.push(next);
    row = next;
  }
  return counters(rows, (r,z)=>+r.has(z));
}
const f = certificate.finite_flip, d = certificate.finite_pair;
assert.deepEqual(finiteRows(f).flips, f.flips);
assert.deepEqual(finiteRows(d).pairs, d.black_pairs);

const torus = certificate.periodic;
let [center,east] = torus.initial_temporal_pair;
const periodicColumns = [];
for (let i = 0; i < torus.space; i++) {
  periodicColumns.push(center);
  const rotate = (center >>> 1) | ((center & 1) << (torus.time-1));
  [center,east] = [rotate ^ (center | east), center];
}
assert.deepEqual([center,east], torus.initial_temporal_pair);
const torusScores = counters(Array.from({length:torus.time+1}, (_,t)=>t),
  (t,z)=>(periodicColumns[(-z+torus.space)%torus.space] >>> (t%torus.time)) & 1);
assert.deepEqual(torusScores.flips, torus.flips);
assert.deepEqual(torusScores.pairs, torus.black_pairs);

const singleton = certificate.genuine_singleton_flip;
let row = 1n;
for (let t = 0; t < singleton.time; t++) row=(row<<2n)^(row|(row<<1n));
const rows = [];
for (let t = singleton.time; t <= singleton.time+singleton.N; t++) {
  rows.push({row,t});
  row=(row<<2n)^(row|(row<<1n));
}
assert.deepEqual(counters(rows, (sample,z)=>Number(sample.row>>BigInt(sample.t+z)&1n)).flips, singleton.flips);
console.log("Verified the simultaneous periodic, finite-support, and genuine singleton witness counts.");
