"use strict";

const assert = require("node:assert/strict");
const { findHigher, makePrimeFamilyIndex } = require("../enumerate-witnesses.cjs");
const expected = require("./direct-family-index-regressions.json");

function exhaustiveFamilies(values, count) {
  const result = [];
  function extend(start, selected) {
    if (selected.length === count) {
      result.push(selected);
      return;
    }
    const missing = count - selected.length;
    for (let index = start; index <= values.length - missing; index++) {
      extend(index + 1, selected.concat(values[index]));
    }
  }
  extend(0, []);
  return result;
}

let comparisons = 0;
for (let size = 1; size <= 8; size++) {
  const primes = [2, 3, 5, 7, 11, 13, 17, 19].slice(0, size);
  for (let count = 0; count <= size + 1; count++) {
    for (const required of [[], [2], [3, 7], [2, 2], [97]]) {
      const families = exhaustiveFamilies(primes, count)
        .filter(family => required.every(prime => family.includes(prime)));
      const indexed = makePrimeFamilyIndex(primes, count, required);
      assert.equal(indexed.total, families.length);
      for (let index = 0; index < indexed.total; index++) {
        assert.deepEqual(indexed.at(index), families[index]);
        comparisons++;
      }
    }
  }
}
assert.equal(comparisons, expected.exact_family_order_comparisons);
const plans = [
  [5, 6, 4, "10000", 0, 10, [2]],
  [5, 6, 4, "10000", -5, -1, [2]],
  [5, 6, 4, "10000", 0, Infinity, [2], [0, 2, 5]],
  [5, 6, 4, "10000", 0, 10, [97]],
  [5, 6, 4, "10000", NaN, 3.8, [2]]
];
for (let index = 0; index < plans.length; index++) {
  assert.deepEqual(JSON.parse(JSON.stringify(findHigher(...plans[index]))),
    expected.full_result_fixtures[index]);
}
console.log(JSON.stringify({ comparisons, witness_fixtures: plans.length, exit_status: 0 }));
