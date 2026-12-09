"use strict";

const {findHigher, makePrimeFamilyIndex, primesThrough} = require("../enumerate-witnesses.cjs");
const {verifyWitness} = require("./verify-witness.cjs");

function compareFamilies(left, right) {
  if (left.length !== right.length) throw new Error("family size mismatch");
  for (let index = 0; index < left.length; index++) {
    if (left[index] < right[index]) return -1;
    if (left[index] > right[index]) return 1;
  }
  return 0;
}

function rankFamily(indexer, family) {
  let first = 0;
  let last = indexer.total;
  while (first < last) {
    const middle = Math.floor((first + last) / 2);
    if (compareFamilies(indexer.at(middle), family) < 0) first = middle + 1;
    else last = middle;
  }
  if (first >= indexer.total || compareFamilies(indexer.at(first), family) !== 0) {
    throw new Error("family does not belong to the exact catalog");
  }
  return first;
}

/**
 * Choose one fewer prefix prime than in the original witness.
 * Include either zero or one prime absent from that witness's prefix.
 */
function nearbyPrefixFamilies(primes, originalSupport) {
  const support = [...originalSupport].sort((left, right) => left - right);
  if (new Set(support).size !== support.length || !support.includes(2) ||
      support.some(prime => !primes.includes(prime))) {
    throw new Error("invalid original prime support");
  }
  const removable = support.filter(prime => prime !== 2);
  const absent = primes.filter(prime => !support.includes(prime));
  const families = new Map();
  function retain(removed, inserted) {
    const family = support.filter(prime => !removed.includes(prime)).concat(inserted)
      .sort((left, right) => left - right);
    families.set(family.join(","), family);
  }
  for (const prime of removable) retain([prime], []);
  for (const added of absent) {
    for (let left = 0; left < removable.length; left++) {
      for (let right = left + 1; right < removable.length; right++) {
        retain([removable[left], removable[right]], [added]);
      }
    }
  }
  return [...families.values()].sort(compareFamilies);
}

function searchWitnessNeighborhood(level, basePrimeCount, originalSupport, nextPrime,
    upper, alreadyCheckedPrefix = 0) {
  const primes = primesThrough(12000);
  const prefix = primes.slice(0, basePrimeCount);
  const position = primes.indexOf(nextPrime);
  if (position < basePrimeCount || !Number.isSafeInteger(alreadyCheckedPrefix) ||
      alreadyCheckedPrefix < 0) {
    throw new Error("invalid prescribed next prime or prior range");
  }
  const selectedCount = originalSupport.length - 1;
  const fixedCount = selectedCount + 1;
  const indexer = makePrimeFamilyIndex(prefix, selectedCount, [2]);
  const families = nearbyPrefixFamilies(prefix, originalSupport);
  const indices = families.map(family => rankFamily(indexer, family));
  const needed = level - fixedCount;
  if (needed < 0) throw new Error("too many prescribed factors");
  const tail = primes.slice(position + 1, position + 1 + needed);
  if (tail.length !== needed) throw new Error("insufficient prime table");
  const completion = tail.reduce((product, prime) => product * BigInt(prime), 1n);
  const bound = BigInt(upper);
  if (bound < 1n) throw new Error("the upper bound must be positive");
  const cap = (bound - 1n) * bound;
  const selected = [];
  const pruned = [];
  const previous = [];
  for (let offset = 0; offset < indices.length; offset++) {
    const index = indices[offset];
    if (index < alreadyCheckedPrefix) {
      previous.push(index);
      continue;
    }
    const product = families[offset].reduce(
      (value, prime) => value * BigInt(prime), BigInt(nextPrime));
    if (product * completion <= cap) selected.push(index);
    else pruned.push(index);
  }
  const excluded = primes.slice(basePrimeCount, position);
  const result = findHigher(level, position + 1, fixedCount, String(bound),
    0, Infinity, [2, nextPrime], selected, excluded);
  return {...result, base_prime_count: basePrimeCount, base_selected_count: selectedCount,
    original_support: originalSupport, next_prime: nextPrime, neighborhood_size: families.length,
    neighborhood_indices: indices, previously_checked_indices: previous,
    product_pruned_indices: pruned, necessary_completion_product: String(completion),
    before: String(bound), after: result.best?.m ?? String(bound),
    verified_witness: result.best ? verifyWitness(result.best, level) : null,
    native_lean_verdict: null};
}

if (require.main === module) {
  const [level, baseCount, support, nextPrime, upper, alreadyChecked = "0"] = process.argv.slice(2);
  console.log(JSON.stringify(searchWitnessNeighborhood(Number(level), Number(baseCount),
    support.split(",").map(Number), Number(nextPrime), upper, Number(alreadyChecked)), null, 2));
}

module.exports = {rankFamily, nearbyPrefixFamilies, searchWitnessNeighborhood};
