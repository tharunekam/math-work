"use strict";

function oddPart(n) {
  return n / (n & -n);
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

function hasExactReturn(n, target) {
  let t = 1n;
  let steps = 0;
  do {
    const difference = n - t;
    const powerOfTwo = difference & -difference;
    const increasingSteps = powerOfTwo.toString(2).length - 2;
    if (steps + increasingSteps >= target) return false;
    steps += increasingSteps;
    t = n - 2n * (difference / powerOfTwo);
    t = oddPart(t + n);
    steps++;
  } while (steps < target && t !== 1n);
  return steps === target && t === 1n;
}

function smallestFactor(n) {
  for (let d = 2n; d * d <= n; d++) {
    if (n % d === 0n) return d;
  }
  return n;
}

// The low bits of -1/n repeat the ordinary period word Q from least to most significant.
function negativeInverse(n, bits, correctBits) {
  let inverse = 1n;
  while (correctBits < bits) {
    correctBits = Math.min(bits, 2 * correctBits);
    inverse = BigInt.asUintN(correctBits, inverse * (2n - n * inverse));
  }
  return BigInt.asUintN(bits, -inverse);
}

function popcountWord(word) {
  let count = word - ((word >>> 1) & 0x55555555);
  count = (count & 0x33333333) + ((count >>> 2) & 0x33333333);
  return (((count + (count >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

// Return the integer represented by the first 'count' set bits, starting at bit zero.
function firstOnes(value, count) {
  const hex = value.toString(16);
  let offset = 0;
  for (let end = hex.length; end > 0; end -= 8, offset += 32) {
    const word = parseInt(hex.slice(Math.max(0, end - 8), end), 16) >>> 0;
    const here = popcountWord(word);
    if (here < count) {
      count -= here;
      continue;
    }
    let remaining = word;
    for (let j = 0; j < count; j++) {
      remaining = (remaining & (remaining - 1)) >>> 0;
    }
    const kept = (word ^ remaining) >>> 0;
    return BigInt.asUintN(offset, value) + (BigInt(kept) << BigInt(offset));
  }
  return null;
}

function satisfiesWordTest(n, c, valuation) {
  let bits = 2 * c;
  while (true) {
    const word = firstOnes(negativeInverse(n, bits, valuation), c);
    if (word !== null) {
      const product = n * word + 1n;
      return (product & (product - 1n)) === 0n;
    }
    bits *= 2;
  }
}

function check(limit, print) {
  // One credited, independently checked factor for each exceptional Fermat number.
  const fermatFactors = new Map([
    [32, 6700417n],
    [64, 274177n],
    [128, 59649589127497217n],
    [256, 1238926361552897n],
    [512, 2424833n],
    [1024, 45592577n],
    [2048, 319489n],
    [4096, 114689n],
    [8192, 2710954639361n],
    [16384, 116928085873074369829035993834596371340386703423373313n],
    [32768, 1214251009n],
    [65536, 825753601n],
    [131072, 31065037602817n]
  ]);
  let tested = 0, afterBound = 0, afterDigits = 0, matches = 0, primes = 0;
  let largestPrime = 0n;
  const composites = [];
  for (let c = 1; c <= limit; c++) {
    const size = BigInt(c);
    const valuation = (size & -size).toString(2).length - 1;
    const odd = c / 2 ** valuation;
    const width = odd.toString(2).length;
    tested += c - valuation;
    for (let x = 1; x <= c - valuation; x++) {
      const a = x + valuation;
      if (odd === 1) {
        if (a !== c) continue;
      } else {
        const pairs = Math.floor(a / (2 * width));
        // The lower bound is nondecreasing in a, including at changes of 'pairs'.
        if (pairs * a - width * pairs * (pairs - 1) > c) break;
      }
      afterBound++;
      const n = (size << BigInt(x)) + 1n;
      if (!satisfiesWordTest(n, c, a)) continue;
      afterDigits++;
      if (!hasExactReturn(n, c)) continue;
      matches++;
      const fermat = n === (1n << size) + 1n && fermatFactors.has(c);
      if (!fermat && n > 1000000000n) throw Error("Unclassified large candidate: " + n);
      const factor = fermat ? fermatFactors.get(c) : smallestFactor(n);
      if (factor === n) {
        primes++;
        if (n > largestPrime) largestPrime = n;
        continue;
      }
      if (factor <= 1n || n % factor !== 0n) throw Error("Invalid factor for " + n);
      const modulus = fermat ? factor : n;
      const residue = modularPower(10n, n - 1n, modulus);
      if (residue === 1n) throw Error("Composite counterexample: " + n);
      const name = fermat ? "F" + Math.log2(c) : n.toString();
      composites.push([c, x, name, factor.toString(), modulus.toString(), residue.toString()]);
    }
  }
  print("Cycle length bound: " + limit);
  print("Admissible exponent pairs: " + tested);
  print("Passed block bound: " + afterBound + ", passed digit test: " + afterDigits);
  print("Exact cycle matches: " + matches);
  print("Trial-division-certified primes: " + primes + ", largest " + largestPrime);
  print("Composite exclusions (c, x, n, divisor, modulus, 10^(n-1) mod modulus):");
  for (const row of composites) print(row.join(" "));
}

if (typeof module !== "undefined" && require.main === module) {
  check(Number(process.argv[2] || 2048), console.log);
}
