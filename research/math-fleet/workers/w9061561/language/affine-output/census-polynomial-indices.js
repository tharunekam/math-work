// Exhaust every fixed index polynomial in the specified finite coefficient box.
// node census-polynomial-indices.js 3 9 4,8,12
// node census-polynomial-indices.js 1-8 2 1,2
"use strict";
const {decideIndices} = require("./polynomial-decision.js");

function census(degree, lowerMax, leading) {
  if (!Number.isSafeInteger(degree) || degree < 1 || !Number.isSafeInteger(lowerMax) ||
      lowerMax < 0 || !leading.length || !leading.every(x => Number.isSafeInteger(x) && x > 0))
    throw new Error("positive degree and leading coefficients, nonnegative lower maximum required");
  const count = (BigInt(lowerMax) + 1n) ** BigInt(degree);
  let checked = 0n, paths = 0n, maxPaths = 0n;
  const infinite = [];
  for (const high of leading) {
    for (let i = 0n; i < count; i++) {
      let q = i;
      const s = [];
      for (let j = 0; j < degree; j++) {
        s.push(Number(q % BigInt(lowerMax + 1)));
        q /= BigInt(lowerMax + 1);
      }
      s.push(high);
      const decision = decideIndices(s);
      checked++;
      const visited = BigInt(decision.paths ?? decision.paths_visited ?? "0");
      paths += visited;
      if (visited > maxPaths) maxPaths = visited;
      if (decision.status === "INFINITE") infinite.push({coefficients: s, decision});
    }
  }
  return {degree, lowerMax, leading, checked: String(checked), paths: String(paths),
    maximum_paths: String(maxPaths), infinite};
}

if (typeof module !== "undefined") module.exports = {census};
if (typeof require !== "undefined" && require.main === module) {
  const [range, lower, heads] = process.argv.slice(2);
  if (!/^\d+(?:-\d+)?$/.test(range ?? "") || !/^\d+$/.test(lower ?? "") ||
      !/^[1-9]\d*(?:,[1-9]\d*)*$/.test(heads ?? "")) {
    console.error("Usage: node census-polynomial-indices.js degree[-degree] lowerMax lead1[,lead2...]");
    process.exitCode = 2;
  } else {
    const [first,last=first] = range.split("-").map(Number);
    const leading = heads.split(",").map(Number);
    if (last < first || !Number.isSafeInteger(last) || new Set(leading).size !== leading.length)
      throw new Error("reversed degree range, unsupported integer, or duplicate leading coefficient");
    for (let d=first; d<=last; d++) console.log(JSON.stringify(census(d, Number(lower), leading)));
  }
}
