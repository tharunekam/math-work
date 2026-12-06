"use strict";

// node verify-flat-coset.js finite131.json
const fs = require("node:fs");
const {makeFlatCosetSolver} = require("./flat-coset");
const weights = [1,3,5,7,9];

function direct(q, support) {
  const length = q.length, flat = Array(length).fill(0), out = [];
  flat[0] = 1;
  function choose(m) {
    if (2 * m >= length) {
      out.push(flat.join(","));
      return;
    }
    let known = 0;
    for (let j = 1; j <= m; ++j)
      known += q[2*j+1]*flat[2*(m-j)] - q[2*j]*flat[2*(m-j)+1];
    const options = m === 0 ? [1] : support[2*m] ? [-1,1] : [0];
    for (const even of options) {
      const odd = known + q[1] * even;
      if (Math.abs(odd) !== support[2*m+1]) continue;
      flat[2*m] = even;
      flat[2*m+1] = odd;
      choose(m + 1);
    }
  }
  choose(0);
  return out.sort();
}

function compare(solver, rows) {
  const expected = direct(solver.oddProduct(rows),solver.parity);
  const found = [];
  const result = solver.solve(rows, x => found.push(x.join(",")));
  if (JSON.stringify(expected) !== JSON.stringify(found.sort()))
    throw Error("reference flat words differ");
  return result;
}

const exhaustive = [];
for (const n of [1,3,5,7,9]) {
  const solver = makeFlatCosetSolver(n);
  const count = weights.reduce((sum, k) => sum + Math.floor(n/k), 0);
  let compatible = 0, flatOutputs = 0, modularCandidates = 0;
  for (let mask = 0; mask < 2 ** count; ++mask) {
    let bit = 0;
    const rows = weights.map(k => [1, ...Array.from({length: Math.floor(n / k)},
      () => (mask >> bit++) & 1 ? -1 : 1)]);
    const result = compare(solver,rows);
    if (result.accepted) ++compatible;
    flatOutputs += result.accepted;
    modularCandidates += result.candidates;
  }
  exhaustive.push({n, oddInputs:2 ** count, compatible, flatOutputs, modularCandidates});
}

const record = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const known = record.rows.map(s => [1, ...Array.from(s,c => c === "+" ? 1 : -1)]);
const solver = makeFlatCosetSolver(131);
const real = compare(solver,weights.map(k => known[k - 1]));
if (solver.nullity !== 6 || real.candidates !== 64 || real.accepted !== 1)
  throw Error("degree-131 regression failed");
let state = 713421;
function next() {
  state = (Math.imul(state,1664525) + 1013904223) >>> 0;
  return state;
}
const trials = 256;
let consistent = 0, accepted = 0;
for (let trial = 0; trial < trials; ++trial) {
  const rows = weights.map(k => [1, ...Array.from({length:Math.floor(131/k)},
    () => (next() >>> 31) ? -1 : 1)]);
  const result = compare(solver,rows);
  if (result.candidates) ++consistent;
  accepted += result.accepted;
}
console.log(JSON.stringify({exhaustive,known131:real,variables:solver.variables,
  rank:solver.rank,nullity:solver.nullity,compatibilityChecks:solver.checks,
  random131:{trials,modularlyConsistent:consistent,accepted}}));
