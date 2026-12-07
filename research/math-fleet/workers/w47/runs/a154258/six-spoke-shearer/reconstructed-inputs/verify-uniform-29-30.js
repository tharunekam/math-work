"use strict";
const fs = require("node:fs");
const path = require("node:path");
const { reconstruct } = require("./verify-complete-model.js");
const { verifyBudgetRow } = require("./replay-all-budgets.js");

function summarize(rows) {
  const primes = [7, 11, 13, 17, 19, 23, 29, 31];
  const expected = new Set();
  for (const p of [0, 1]) {
    for (let i = 0; i < primes.length; i++) {
      for (let j = i + 1; j < primes.length; j++) {
        const support = primes.filter((_, index) => index !== i && index !== j);
        expected.add([p, ...support].join(","));
      }
    }
  }
  for (const [i, row] of rows.entries()) {
    const key = [row.p, ...row.U].join(",");
    if (row.i !== i || !expected.delete(key)) throw Error("missing or duplicated configuration " + key);
    if (!Array.isArray(row.survivors) || row.survivors.length !== 43 ||
        row.survivors.some(x => !Number.isSafeInteger(x)) || !Number.isSafeInteger(row.N) ||
        row.N <= 0 || row.survivors[29 + row.p] <= 0) throw Error("invalid certificate " + i);
  }
  if (expected.size !== 0 || rows.length !== 56) throw Error("incomplete census");
  const pp = [0, 1].map(p => {
    const group = rows.filter(row => row.p === p);
    function compare(a, b) {
      const t = BigInt(a.survivors[29+p]) * BigInt(b.N) - BigInt(b.survivors[29+p]) * BigInt(a.N);
      return t < 0n ? -1 : t > 0n ? 1 : 0;
    }
    const min = group.slice().sort(compare)[0];
    return {
      p,
      positive_by_budget: Array.from({length: 43}, (_, k) => group.filter(row => row.survivors[k] > 0).length),
      minimum: {i: min.i, U: min.U, F: min.F, numerator: min.survivors[29+p], denominator: min.N}
    };
  });
  return {rows: rows.length, orientations: rows.reduce((n, row) => n + row.orientations, 0),
    endpoints: rows.reduce((n, row) => n + row.endpoints, 0), values: rows.length * 43, pp};
}
module.exports = { summarize };
if (require.main === module) {
  const read = name => JSON.parse(fs.readFileSync(path.join(__dirname, name), "utf8"));
  const receipt = read("uniform-29-30.json");
  const expectedFiles = Array.from({length: 14}, (_, i) => "complete-29-30-" + String(i + 1).padStart(2, "0") + ".json");
  if (JSON.stringify(expectedFiles) !== JSON.stringify(receipt.row_files)) throw Error("row file list");
  const rows = expectedFiles.flatMap(read);
  const summary = summarize(rows);
  if (JSON.stringify(summary) !== JSON.stringify(receipt.census)) throw Error("summary mismatch");
  const {data, orientation} = reconstruct(read);
  for (const row of rows) verifyBudgetRow(data, orientation, row);
  console.log(JSON.stringify(summary));
}
