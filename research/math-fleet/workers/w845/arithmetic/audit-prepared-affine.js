"use strict";
const {exactProduct} = require("./global-coefficient-sat");
const {solve: basicSolve} = require("./frozen-raw-search");
const {prepareAffine} = require("./prepared-affine");

function makeFlatPrefix(horizon, initialSeed) {
  let seed = initialSeed >>> 0;
  function random(limit) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed % limit;
  }
  const rows = Array.from({length: 9}, () => [1]);
  function extend(degree) {
    const active = Array.from({length: 9}, (_, i) => i).filter(i => degree % (i + 1) === 0);
    const masks = Array.from({length: 2 ** active.length}, (_, i) => i);
    for (let i = masks.length - 1; i > 0; --i) {
      const j = random(i + 1);
      [masks[i], masks[j]] = [masks[j], masks[i]];
    }
    for (const mask of masks) {
      active.forEach((row, bit) => rows[row].push((mask >> bit) & 1 ? -1 : 1));
      const coefficient = exactProduct(rows, degree)[degree];
      if (coefficient >= -1n && coefficient <= 1n &&
          (degree === horizon || extend(degree + 1))) return true;
      active.forEach(row => rows[row].pop());
    }
    return false;
  }
  if (!extend(1)) throw Error("no small signing");
  if (exactProduct(rows, horizon).some(x => x < -1n || x > 1n)) throw Error("bad generated stem");
  return rows.map(row => row.slice(1).map(sign => sign === 1 ? "+" : "-").join(""));
}

function auditPreparedAffine() {
  const cases = [];
  for (const held of [8, 10, 12, 14, 16, 18, 20]) {
    for (let sample = 0; sample < 8; sample++) {
      const seed = 1009 * held + sample;
      const words = makeFlatPrefix(held, seed);
      const target = 2 * held - 1;
      const reference = basicSolve(words, held, target);
      const solve = prepareAffine(words, held, target);
      const result = solve(words);
      if (!result.complete || Boolean(result.rows) !== reference.exists) {
        throw Error("prepared and plain search disagree");
      }
      if (result.rows) {
        if (result.rows.some((row, i) => !row.startsWith(words[i]))) throw Error("frozen prefix changed");
        const rows = result.rows.map(row => [1, ...Array.from(row, sign => sign === "+" ? 1 : -1)]);
        if (exactProduct(rows, target).some(x => x < -1n || x > 1n)) throw Error("returned witness is not flat");
      }
      const capped = solve(words, 0);
      if (capped.complete || capped.rows) throw Error("zero visit budget reported a verdict");
      cases.push({held, target, seed, words, exists: reference.exists,
        basic_visits: reference.visited, prepared_visits: result.visited});
    }
  }
  return {cases, total: cases.length, satisfiable: cases.filter(x => x.exists).length,
    unsatisfiable: cases.filter(x => !x.exists).length, zero_budget_checks: cases.length};
}

module.exports = {auditPreparedAffine};
if (require.main === module) {
  process.stdout.write(JSON.stringify(auditPreparedAffine(), null, 2) + "\n");
}
