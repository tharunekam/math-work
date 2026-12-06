"use strict";
const fs = require("node:fs");
const path = require("node:path");
const {check} = require("./check-fixed-raw-box");
const root = process.argv[2] || ".";
const read = name => JSON.parse(fs.readFileSync(path.join(root, name), "utf8"));
const incumbent = read("public121.json").rows;
const cases = read("capped83.json");
const descent = read("signed-directions.json");
const binary = new Map();
for (let shard = 0; shard < 4; ++shard) {
  const data = read("binary-directions-" + shard + ".json");
  if (data.part !== shard || data.parts !== 4) throw Error("incorrect shard");
  for (const r of data.results) {
    if (r.status !== "excluded" || r.prop || binary.has(r.i)) throw Error("incorrect binary certificate");
    binary.set(r.i, r.certificate);
  }
}
if (cases.length !== 628 || descent.length !== cases.length) throw Error("incorrect case inventory");
const ids = new Set();
let signed = 0, usedBinary = 0;
for (let i = 0; i < cases.length; ++i) {
  const {id, j, words} = cases[i];
  const key = id + "/" + j;
  if (ids.has(key)) throw Error("duplicate raw branch key " + key);
  ids.add(key);
  const isSigned = descent[i].status === "excluded";
  if (isSigned === binary.has(i)) throw Error("certificate coverage mismatch at " + i);
  const cert = isSigned ? descent[i] : binary.get(i);
  if (!check(incumbent, words, cert, isSigned ? "signed" : "binary", 83, 91, 97, 136)) {
    throw Error("invalid original-polynomial certificate at " + i);
  }
  if (isSigned) ++signed; else ++usedBinary;
}
if (signed !== 472 || usedBinary !== 156 || binary.size !== usedBinary) throw Error("unexpected totals");
console.log("PASS 628 distinct systems, 472 signed and 156 binary box certificates, all proved directly over BigInt.");
