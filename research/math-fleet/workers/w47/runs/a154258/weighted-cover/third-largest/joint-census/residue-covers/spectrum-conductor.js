"use strict";
const fs = require("node:fs");
const path = require("node:path");
const root = path.resolve(process.argv[2] || path.join(__dirname, "../../../.."));
const { matrix } = require(path.join(root, "period-upper/bounded-cover.js"));
const { solveFixed } = require(path.join(root, "cardinal-25/period-pools/fixed-search.js"));
const small = JSON.parse(fs.readFileSync(path.join(root, "period-upper/period-table-480.json")));
const exceptional = require("./pisano-spectrum-six.json").periods;

function weight(m) {
  let cost = (m % 2 === 1) ? 1 : 0;
  for (let p = 2; p <= m; p++) {
    while (m % p === 0) {
      m /= p;
      cost += p === 2 ? 1 : (p-1)/2;
    }
  }
  return cost;
}

const possible = Array.from({length: 486}, (_, i) => i+1).filter(m => weight(m) <= 6);
const maximal = possible.filter(m => !possible.some(n => n > m && n % m === 0));
const raw = small.periods.concat(exceptional.flatMap(row => row.primes.map(p => [p,row.T])));
const results = [];
for (const m of maximal.filter(m => !process.argv[3] || m === Number(process.argv[3]))) {
  const pool = raw.filter(([,t]) => (6*m)%t === 0).map(([p,t]) => ({p,t}));
  for (const parity of [0,1]) {
    const samples = 8192, seed = 35117;
    const verdict = solveFixed(matrix(pool, parity, samples, seed), samples, 18000, 18);
    if (verdict.feasible !== false) throw Error("Incomplete exclusion for "+m+", parity "+parity);
    results.push({M:m, parity, primeCount:pool.length, samples, seed, verdict});
    if (global.gc) global.gc();
  }
}
console.log(JSON.stringify(results,null,2));
