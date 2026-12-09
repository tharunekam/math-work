"use strict";

function validateSearch(legacySource, currentSource) {
  function assert(condition, message) {
    if (!condition) throw new Error(message);
  }
  function load(source, instrument = false) {
    let body = source.split("\nif (require.main === module)")[0];
    if (instrument) {
      body = body.replace("candidates++;", "candidates++; visits.push(String(m));")
        .replace("              upper = m;", "");
    }
    return new Function("let visits = [];\n" + body +
      "\nreturn {findHigher, subsetSums, visited: () => visits, clear: () => { visits = []; }};")();
  }
  const legacy = load(legacySource), current = load(currentSource);
  let sumCases = 0, witnessCases = 0, coverageCases = 0, coverageCandidates = 0;
  for (let modulus = 2n; modulus <= 51n; modulus++) {
    for (let length = 0; length <= 9; length++) {
      const entries = Array.from({length}, (_, i) => (BigInt(i) * 17n + 3n) % modulus);
      const expected = legacy.subsetSums(entries, modulus).sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
      const actual = current.subsetSums(entries, modulus);
      assert(JSON.stringify(expected.map(String)) === JSON.stringify(actual.map(String)),
        "sorted subset sums lost a value or multiplicity");
      sumCases++;
    }
  }
  const fixtures = [];
  for (const upper of [-4, 0, 1, 5, 6, 30, 100, 1000]) {
    for (let initial = 1; initial <= 7; initial++) {
      for (const fixed of [0, Math.min(2, initial), initial]) {
        for (const level of [1, 3, 5]) {
          fixtures.push([level, initial, fixed, String(upper), 0, Infinity, fixed ? [2] : []]);
        }
      }
    }
  }
  fixtures.push(
    [4,8,3,"1000",-5,Infinity,[2]],
    [3,5,3,"1000",NaN,-1,[2]],
    [5,8,4,"10000",0,Infinity,[2],[0,3,7,10]],
    [3,2,2,"1000",0,Infinity,[7]],
    [3,5,3,"1000",0,Infinity,[2,2]],
    [4,6,3,"1000",0,Infinity,[2],[]]
  );
  for (const args of fixtures) {
    const expected = legacy.findHigher(...args), actual = current.findHigher(...args);
    assert((expected.best?.m ?? null) === (actual.best?.m ?? null), "best witness changed");
    assert(expected.ranges === actual.ranges && expected.totalFamilies === actual.totalFamilies,
      "family selection changed");
    witnessCases++;
  }
  const fullLegacy = load(legacySource, true), fullCurrent = load(currentSource, true);
  for (const upper of [1,5,30,1000]) {
    for (let initial = 1; initial <= 7; initial++) {
      for (const fixed of [0,Math.min(2,initial),initial]) {
        const args = [5,initial,fixed,String(upper),0,Infinity,fixed ? [2] : []];
        fullLegacy.clear();
        fullCurrent.clear();
        fullLegacy.findHigher(...args);
        fullCurrent.findHigher(...args);
        const before = fullLegacy.visited().sort(), after = fullCurrent.visited().sort();
        assert(JSON.stringify(before) === JSON.stringify(after), "complete CRT candidate multiset changed");
        coverageCases++;
        coverageCandidates += before.length;
      }
    }
  }
  const large = [
    {args:[30,26,21,"117856939876894379285296094",0,Infinity,[2,101],[25]],
      expected:"58230191320850426443427939"},
    {args:[31,26,22,"2573554987751479983938279671",0,Infinity,[2],[2549]],
      expected:"2573554987751479983938279670"}
  ];
  for (const {args,expected} of large) {
    assert(legacy.findHigher(...args).best?.m === expected, "reference witness fixture changed");
    assert(current.findHigher(...args).best?.m === expected, "large witness was lost");
  }
  return {status:"passed",subset_sum_cases:sumCases,witness_comparisons:witnessCases,
    full_candidate_multiset_cases:coverageCases,full_candidate_multiset_size:coverageCandidates,
    independently_verified_large_witnesses:large.map(x => x.expected)};
}

function validateExcludedFamilies(legacySource, currentSource) {
  const load = source => new Function(source.split("\nif (require.main === module)")[0] +
    "\nreturn {findHigher,makePrimeFamilyIndex,primesThrough};")();
  const legacy = load(legacySource), current = load(currentSource);
  const primes = current.primesThrough(12000);
  let comparisons = 0;
  function compare(expected, actual) {
    if (expected.best?.m !== actual.best?.m || expected.ranges !== actual.ranges) {
      throw new Error("The excluded-prime search differs from the explicit full-catalog projection");
    }
    comparisons++;
  }
  for (const initial of [4,6,8]) {
    for (const fixed of [2,3]) {
      for (const excluded of [[],[3],[3,5],[257],[2],[5,5]]) {
        const full = legacy.makePrimeFamilyIndex(primes.slice(0,initial),fixed,[2]);
        const mapping = [];
        for (let index = 0; index < full.total; index++) {
          if (full.at(index).every(prime => !excluded.includes(prime))) mapping.push(index);
        }
        for (const slice of [[0,Infinity],[-3,Infinity],[1,3],[NaN,-1]]) {
          compare(
            legacy.findHigher(5,initial,fixed,"10000",0,Infinity,[2],mapping.slice(...slice)),
            current.findHigher(5,initial,fixed,"10000",slice[0],slice[1],[2],undefined,excluded));
        }
        const selected = mapping.length > 1 ? [0,mapping.length-1] : mapping.length ? [0] : [];
        compare(
          legacy.findHigher(5,initial,fixed,"10000",0,Infinity,[2],selected.map(index => mapping[index])),
          current.findHigher(5,initial,fixed,"10000",0,Infinity,[2],selected,excluded));
      }
    }
  }
  return {status:"passed",projected_family_comparisons:comparisons};
}

if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  if (!process.argv[2]) throw new Error("Pass the pinned legacy source file as the first argument");
  const legacy = fs.readFileSync(process.argv[2], "utf8");
  const current = fs.readFileSync(process.argv[3] || path.join(__dirname, "enumerate-witnesses.cjs"), "utf8");
  console.log(JSON.stringify({legacy:validateSearch(legacy,current),excluded:validateExcludedFamilies(legacy,current)},null,2));
}
module.exports = {validateSearch,validateExcludedFamilies};
