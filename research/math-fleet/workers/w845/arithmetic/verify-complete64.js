"use strict";

// node verify-complete64.js finite131.json
const fs = require("node:fs");
const {solve,signRows,product} = require("./frozen-raw-search");

function children(words, degree) {
  const raw = signRows(words,degree - 1);
  const known = product(raw,degree)[degree];
  const active = [];
  for (let k = 1; k <= 9; ++k) if (degree % k === 0) active.push(k);
  const out = [];
  for (let mask = 0; mask < 2 ** active.length; ++mask) {
    let coefficient = known;
    const next = words.slice();
    for (const [i,k] of active.entries()) {
      const sign = (mask >> i) & 1 ? -1 : 1;
      coefficient += sign;
      next[k - 1] += sign === 1 ? "+" : "-";
    }
    if (Math.abs(coefficient) <= 1) out.push(next);
  }
  return out;
}

const seed = JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const held = seed.rows.map((word,i) => word.slice(0,Math.floor(64/(i+1))));
const at65 = children(held,65);
const at66 = at65.flatMap(x => children(x,66));
let directVisits = 0, deeperVisits = 0, leaves = 0;
const splitCounts = [];
for (const words of at66) {
  if (!words.every((word,k) => seed.rows[k].startsWith(word))) {
    const result = solve(words,66,132);
    if (result.exists) throw Error("unexpected extension at held degree 66");
    directVisits += result.visited;
    continue;
  }
  let layer = [words];
  for (let n = 67; n <= 73; ++n) {
    layer = layer.flatMap(rowSet => children(rowSet,n));
    splitCounts.push(layer.length);
  }
  for (const rowSet of layer) {
    const result = solve(rowSet,73,132);
    if (result.exists) throw Error("unexpected extension at held degree 73");
    deeperVisits += result.visited;
    ++leaves;
  }
}
if (at65.length !== 2 || at66.length !== 15 || leaves !== 163 ||
    directVisits !== 18933 || deeperVisits !== 33268719)
  throw Error("unexpected exact search totals");
console.log(JSON.stringify({held:64,target:132,at65:at65.length,at66:at66.length,
  splitCounts,leaves,directVisits,deeperVisits,totalVisits:directVisits+deeperVisits,
  exists:false}));
