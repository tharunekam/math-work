"use strict";

// A positive-witness search. Rejected positions are not used as a proof of minimality.
function primesThrough(maximum) {
  const primes = [];
  for (let candidate = 2; candidate <= maximum; candidate++) {
    if (primes.every(p => p * p > candidate || candidate % p !== 0)) {
      primes.push(candidate);
    }
  }
  return primes;
}

function makePrimeFamilyIndex(values, count, requiredValues) {
  const required = [...new Set(requiredValues)];
  const available = values.filter(value => !required.includes(value));
  const needed = count - required.length;
  if (needed < 0 || needed > available.length ||
      required.some(value => !values.includes(value))) {
    return { total: 0, at() { throw new Error("empty family index"); } };
  }
  const binomial = Array.from({ length: available.length + 1 },
    () => new Array(needed + 1).fill(0n));
  for (let n = 0; n <= available.length; n++) {
    binomial[n][0] = 1n;
    for (let k = 1; k <= Math.min(n, needed); k++) {
      binomial[n][k] = binomial[n - 1][k - 1] + binomial[n - 1][k];
    }
  }
  const totalExact = binomial[available.length][needed];
  if (totalExact > BigInt(Number.MAX_SAFE_INTEGER)) {
    throw new Error("family count exceeds exact JavaScript indices");
  }
  const total = Number(totalExact);
  function at(index) {
    if (!Number.isSafeInteger(index) || index < 0 || index >= total) {
      throw new Error("invalid family index");
    }
    let rank = BigInt(index);
    let remaining = needed;
    let position = 0;
    const family = required.slice();
    while (remaining > 0) {
      const block = binomial[available.length - position - 1][remaining - 1];
      if (rank < block) {
        family.push(available[position]);
        remaining--;
      } else {
        rank -= block;
      }
      position++;
    }
    return family.sort((left, right) => left - right);
  }
  return { total, at };
}

function normalizeFamilySlice(index, total) {
  const truncated = Math.trunc(index);
  const integer = Number.isNaN(truncated) ? 0 : truncated;
  return integer < 0 ? Math.max(total + integer, 0) : Math.min(integer, total);
}

function subsetSums(values, modulus) {
  const sums = [0n];
  for (const value of values) {
    const previousLength = sums.length;
    for (let i = 0; i < previousLength; i++) {
      const sum = sums[i] + value;
      sums.push(sum < modulus ? sum : sum - modulus);
    }
  }
  return sums;
}

function lowerBound(values, target) {
  let first = 0, last = values.length;
  while (first < last) {
    const middle = (first + last) >>> 1;
    if (values[middle] < target) first = middle + 1;
    else last = middle;
  }
  return first;
}

function modularPower(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent & 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}

function primeBelow64(n) {
  if (n < 2n || n >= 1n << 64n) return false;
  if (n === 2n) return true;
  if (!(n & 1n)) return false;
  let d = n - 1n, twos = 0;
  while (!(d & 1n)) {
    d >>= 1n;
    twos++;
  }
  const bases = [2n, 325n, 9375n, 28178n, 450775n, 9780504n, 1795265022n];
  return bases.every(base => {
    if (base % n === 0n) return true;
    let power = modularPower(base % n, d, n);
    if (power === 1n || power === n - 1n) return true;
    for (let i = 1; i < twos; i++) {
      power = power * power % n;
      if (power === n - 1n) return true;
    }
    return false;
  });
}

function removePrime(value, prime, factors) {
  let exponent = 0;
  while (value % prime === 0n) {
    value /= prime;
    exponent++;
  }
  if (exponent > 0) factors.push([String(prime), exponent]);
  return value;
}

function factorPair(m, fixed, remainingPrimes, level, originalPrimeCount) {
  let left = m, right = m + 1n;
  const leftFactors = [], rightFactors = [];
  for (const prime of fixed) {
    if (left % prime === 0n) left = removePrime(left, prime, leftFactors);
    else right = removePrime(right, prime, rightFactors);
  }
  for (let i = 0; i < remainingPrimes.length; i++) {
    const prime = remainingPrimes[i];
    left = removePrime(left, prime, leftFactors);
    right = removePrime(right, prime, rightFactors);
    const needed = level - leftFactors.length - rightFactors.length;
    if (needed > 0 && (i === 0 || (i + originalPrimeCount) % 8 === 0)) {
      if (prime ** BigInt(needed) > left * right) return undefined;
    }
    if (left === 1n && right === 1n) break;
  }
  const needed = level - leftFactors.length - rightFactors.length;
  if (needed > Number(left > 1n) + Number(right > 1n)) return undefined;
  if (left > 1n) {
    if (!primeBelow64(left)) return undefined;
    leftFactors.push([String(left), 1]);
  }
  if (right > 1n) {
    if (!primeBelow64(right)) return undefined;
    rightFactors.push([String(right), 1]);
  }
  if (leftFactors.length + rightFactors.length < level) return undefined;
  const product = factors => factors.reduce((v, [p, e]) => v * BigInt(p) ** BigInt(e), 1n);
  if (product(leftFactors) !== m || product(rightFactors) !== m + 1n) {
    throw new Error("Incomplete factorization");
  }
  return { m: String(m), left: leftFactors, right: rightFactors };
}

function firstPronicAtLeast(value) {
  if (value <= 0n) return 0n;
  let root = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
  let next = (root + value / root) >> 1n;
  while (next < root) {
    root = next;
    next = (root + value / root) >> 1n;
  }
  return root * (root + 1n) < value ? root + 1n : root;
}

function findHigher(level, initialCount, fixedCount, initialMaximum, start = 0, stop = Infinity, requiredPrimes = [], familyIndices) {
  const primes = primesThrough(12000);
  const initial = primes.slice(0, initialCount);
  const remaining = primes.slice(initialCount).map(BigInt);
  const families = makePrimeFamilyIndex(initial, fixedCount, requiredPrimes);
  let upper = BigInt(initialMaximum), best;
  let candidates = 0, factored = 0, viable = 0, ranges = 0, prunedFamilies = 0;
  const completionProduct = remaining.slice(0, Math.max(0, level - fixedCount))
    .reduce((product, prime) => product * prime, 1n);

  if (familyIndices !== undefined &&
      (new Set(familyIndices).size !== familyIndices.length ||
        familyIndices.some(index => !Number.isSafeInteger(index) || index < 0 || index >= families.total))) {
    throw new Error("invalid explicit family indices");
  }
  const firstFamily = normalizeFamilySlice(start, families.total);
  const lastFamily = normalizeFamilySlice(stop, families.total);
  const selectedCount = familyIndices === undefined
    ? Math.max(lastFamily - firstFamily, 0)
    : familyIndices.length;
  for (let offset = 0; offset < selectedCount; offset++) {
    const familyIndex = familyIndices === undefined ? firstFamily + offset : familyIndices[offset];
    const fixed = families.at(familyIndex);
    const selected = new Set(fixed);
    const omitted = initial.filter(p => !selected.has(p)).map(BigInt);
    const divisors = fixed.map(BigInt);
    const modulus = divisors.reduce((product, p) => product * p, 1n);

    const necessaryProduct = modulus * completionProduct;
    if (upper <= 1n || (upper - 1n) * upper < necessaryProduct) {
      ranges++;
      prunedFamilies++;
      continue;
    }
    const minimum = firstPronicAtLeast(necessaryProduct);

    // Negative CRT idempotents encode the choice of r or r+1 for every fixed prime.
    const entries = divisors.map(p => {
      const partial = modulus / p;
      let inverse = 1n;
      while (partial * inverse % p !== 1n) inverse++;
      return modulus - partial * inverse;
    });
    const half = entries.length >>> 1;
    const first = subsetSums(entries.slice(0, half), modulus);
    const second = subsetSums(entries.slice(half), modulus);
    second.sort((a, b) => a < b ? -1 : a > b ? 1 : 0);

    for (const x of first) {
      for (const shift of [0n, modulus]) {
        const residueMinimum = upper <= modulus ? minimum : 0n;
        const lo = shift + residueMinimum - x;
        const hi = shift + (upper < modulus ? upper : modulus) - x;
        if (hi <= 0n || lo >= modulus) continue;
        const begin = lowerBound(second, lo < 0n ? 0n : lo);
        const end = lowerBound(second, hi > modulus ? modulus : hi);
        for (let index = begin; index < end; index++) {
          const residue = x + second[index] - shift;
          const firstValue = residue < minimum
            ? residue + ((minimum - residue + modulus - 1n) / modulus) * modulus
            : residue;
          for (let m = firstValue; m < upper; m += modulus) {
            if (m <= 0n) continue;
            candidates++;
            if (omitted.some(p => m % p === 0n || (m + 1n) % p === 0n)) continue;
            factored++;
            const result = factorPair(m, divisors, remaining, level, initialCount);
            if (result) {
              viable++;
              upper = m;
              best = { ...result, fixed };
            }
          }
        }
      }
    }
    ranges++;
  }
  return {level, initialCount, fixedCount, requiredPrimes, familyIndices, totalFamilies: families.total,
    ranges, candidates, factored, viable, prunedFamilies, best};
}

const plans = [
  [26,20,18,"4010464608748646241830"],
  [27,21,19,"100000000000000000000000"],
  [28,22,20,"3000000000000000000000000"],
  [29,23,21,"100000000000000000000000000"],
  [30,24,22,"3000000000000000000000000000"],
  [31,25,23,"50000000000000000000000000000"],
  [32,26,24,"1000000000000000000000000000000"],
  [33,27,25,"30000000000000000000000000000000"],
  [34,28,26,"1000000000000000000000000000000000"],
];

if (require.main === module) {
  for (const plan of plans) console.log(JSON.stringify(findHigher(...plan)));
}
module.exports = { findHigher, makePrimeFamilyIndex, firstPronicAtLeast };
