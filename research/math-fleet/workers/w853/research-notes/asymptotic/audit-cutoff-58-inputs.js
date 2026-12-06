"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

function roundedProposal(file) {
  const source = fs.readFileSync(file, "utf8");
  const first = source.indexOf("function approximate(");
  assert(first >= 0, "missing scale proposal in " + file);
  let end = source.indexOf("{", first) + 1;
  let depth = 1;
  for (; depth > 0; end++) {
    assert(end < source.length, "unclosed function in " + file);
    if (source[end] === "{") depth++;
    if (source[end] === "}") depth--;
  }
  return new Function(source.slice(first, end) + ";return approximate;")();
}

function verify(dir) {
  const ar = path.resolve(dir, "../../arithmetic");
  const get = name => require(path.join(ar, name));
  const original = get("exact-cofactor-lags-21-60.json");
  const normalized = get("natural-normalized-21-169.json").rows;
  const {permanent} = get("path-distance-transfer.js");
  const {allFirstMinors} = get("dense-first-minors.js");
  const exact = get("exact-cofactor-lags.js");
  const norm = get("natural-normalized-prefix.js");
  const kernel = roundedProposal(path.join(dir, "natural-schatten-tangents.js"));
  const cofScale = roundedProposal(path.join(ar, "exact-cofactor-lags.js"));
  const normScale = roundedProposal(path.join(ar, "natural-normalized-prefix.js"));
  const rows = [];
  for (const n of [58, 59, 60]) {
    assert.deepEqual(cofScale(n), kernel(n));
    assert.deepEqual(normScale(n), kernel(n));
    const P = permanent(n);
    const row = exact.verify(n, allFirstMinors);
    assert.equal(BigInt(row.naturalPermanent), P);
    assert.deepEqual(row, original.find(record => record.order === n));
    const bound = norm.interval(n, P);
    assert.deepEqual(bound, normalized.find(record => record.order === n));
    rows.push({n, permanent: P.toString(), lagCount: row.lagRows.length, normalizedLower: bound.normalizedLower, normalizedUpper: bound.normalizedUpper});
  }
  return rows;
}
if (require.main === module) {
  const dir = process.argv[2] ? path.resolve(process.argv[2]) : __dirname;
  console.log(JSON.stringify(verify(dir), null, 2));
}
module.exports = {verify};
