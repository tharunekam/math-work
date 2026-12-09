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

function subsetSums(entries, modulus) {
  let sorted = [0n];
  for (const entry of entries) {
    const cutoff = modulus - entry;
    const count = sorted.length;
    let middle = 0;
    while (middle < count && sorted[middle] < cutoff) middle++;
    const shifted = new Array(count);
    let position = 0;
    for (let index = middle; index < count; index++) shifted[position++] = sorted[index] - cutoff;
    for (let index = 0; index < middle; index++) shifted[position++] = sorted[index] + entry;
    const merged = new Array(2 * count);
    let left = 0, right = 0;
    for (let index = 0; index < merged.length; index++) {
      if (right === count || (left < count && sorted[left] < shifted[right])) {
        merged[index] = sorted[left++];
      } else {
        merged[index] = shifted[right++];
      }
    }
    sorted = merged;
  }
  return sorted;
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

function gcdBigInt(left, right) {
  while (right !== 0n) {
    const remainder = left % right;
    left = right;
    right = remainder;
  }
  return left;
}

function brentFactor(value, budget) {
  if (value % 2n === 0n) return 2n;
  for (const constant of [1n, 3n, 5n, 7n, 11n]) {
    let current = 2n;
    let blockLength = 1;
    let divisor = 1n;
    let previous = 0n;
    let saved = current;
    function advance(point) {
      budget.remaining--;
      return (point * point + constant) % value;
    }
    while (divisor === 1n && budget.remaining > 0) {
      previous = current;
      for (let step = 0; step < blockLength && budget.remaining > 0; step++) {
        current = advance(current);
      }
      let offset = 0;
      while (offset < blockLength && divisor === 1n && budget.remaining > 0) {
        saved = current;
        let product = 1n;
        const count = Math.min(64, blockLength - offset, budget.remaining);
        for (let step = 0; step < count; step++) {
          current = advance(current);
          const difference = previous > current ? previous - current : current - previous;
          product = product * difference % value;
        }
        divisor = gcdBigInt(product, value);
        offset += count;
      }
      blockLength *= 2;
    }
    if (divisor === value) {
      divisor = 1n;
      while (divisor === 1n && budget.remaining > 0) {
        saved = advance(saved);
        const difference = previous > saved ? previous - saved : saved - previous;
        divisor = gcdBigInt(difference, value);
      }
    }
    if (divisor > 1n && divisor < value) return divisor;
    if (budget.remaining <= 0) return null;
  }
  return null;
}

function factorComplete64(value, maximumSteps = 300000) {
  if (value < 1n || !Number.isSafeInteger(maximumSteps) || maximumSteps < 0) {
    throw new Error("invalid residual factorization parameters");
  }
  if (value >= 1n << 64n) {
    return {complete: false, reason: "residual exceeds the deterministic primality domain"};
  }
  const budget = {remaining: maximumSteps};
  const pending = [value];
  const factors = [];
  while (pending.length) {
    const current = pending.pop();
    if (current === 1n) continue;
    if (primeBelow64(current)) {
      factors.push(current);
      continue;
    }
    const divisor = brentFactor(current, budget);
    if (divisor === null) {
      return {complete: false, reason: "residual factorization budget exhausted",
        steps: maximumSteps - budget.remaining};
    }
    if (current % divisor !== 0n || divisor <= 1n || divisor >= current) {
      throw new Error("invalid residual divisor");
    }
    pending.push(divisor, current / divisor);
  }
  factors.sort((left, right) => left < right ? -1 : left > right ? 1 : 0);
  const powers = [];
  for (const prime of factors) {
    const previous = powers.at(-1);
    if (previous && previous[0] === String(prime)) previous[1]++;
    else powers.push([String(prime), 1]);
  }
  const product = powers.reduce((result, [prime, exponent]) =>
    result * BigInt(prime) ** BigInt(exponent), 1n);
  if (product !== value) throw new Error("incomplete residual product");
  return {complete: true, factors: powers, steps: maximumSteps - budget.remaining};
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

function factorPair(m, fixed, remainingPrimes, level, originalPrimeCount, lowerBoundAfter, unresolved) {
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
      const minimum = lowerBoundAfter ? lowerBoundAfter(i, needed) : prime ** BigInt(needed);
      if (minimum > left * right) return undefined;
    }
    if (left === 1n && right === 1n) break;
  }
  const leftCompletion = factorComplete64(left);
  const rightCompletion = factorComplete64(right);
  if (!leftCompletion.complete || !rightCompletion.complete) {
    unresolved.push({m: String(m), left: String(left), right: String(right),
      known_factors: leftFactors.length + rightFactors.length,
      left_status: leftCompletion, right_status: rightCompletion});
    return undefined;
  }
  leftFactors.push(...leftCompletion.factors);
  rightFactors.push(...rightCompletion.factors);
  if (leftFactors.length + rightFactors.length < level) return undefined;
  const product = factors => factors.reduce((v, [p, e]) => v * BigInt(p) ** BigInt(e), 1n);
  if (product(leftFactors) !== m || product(rightFactors) !== m + 1n) {
    throw new Error("Incomplete factorization");
  }
  return { m: String(m), left: leftFactors, right: rightFactors };
}

function findHigher(level, initialCount, fixedCount, initialMaximum, start = 0, stop = Infinity, requiredPrimes = [], familyIndices, excludedPrimes = []) {
  const primes = primesThrough(12000);
  const initial = primes.slice(0, initialCount);
  const remaining = primes.slice(initialCount).map(BigInt);
  const permitted = initial.filter(prime => !excludedPrimes.includes(prime));
  const families = makePrimeFamilyIndex(permitted, fixedCount, requiredPrimes);
  const lowerProducts = remaining.map(() => [1n]);
  function lowerBoundAfter(index, needed) {
    const products = lowerProducts[index];
    while (products.length <= needed) {
      const nextPrime = remaining[index + products.length] ?? remaining[remaining.length - 1];
      products.push(products[products.length - 1] * nextPrime);
    }
    return products[needed];
  }
  let upper = BigInt(initialMaximum), best;
  let candidates = 0, factored = 0, viable = 0, ranges = 0;
  const unresolved = [];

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

    // Decreasing left sums permit monotone scans of both right-hand bounds.
    // The candidate loop also applies every newly improved upper bound.
    for (const shift of [0n, modulus]) {
      let begin = 0, end = 0;
      for (let position = first.length - 1; position >= 0; position--) {
        const x = first[position];
        const lo = shift - x;
        const hi = shift + (upper < modulus ? upper : modulus) - x;
        while (begin < second.length && second[begin] < lo) begin++;
        if (end < begin) end = begin;
        while (end < second.length && second[end] < hi) end++;
        for (let index = begin; index < end; index++) {
          for (let m = x + second[index] - shift; m < upper; m += modulus) {
            if (m <= 0n) continue;
            candidates++;
            if (omitted.some(p => m % p === 0n || (m + 1n) % p === 0n)) continue;
            factored++;
            const result = factorPair(m, divisors, remaining, level, initialCount, lowerBoundAfter, unresolved);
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
  return {level, initialCount, fixedCount, requiredPrimes, familyIndices, excludedPrimes, totalFamilies: families.total,
    ranges, candidates, factored, viable, best, unresolved};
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
module.exports = { findHigher, makePrimeFamilyIndex, primesThrough };
