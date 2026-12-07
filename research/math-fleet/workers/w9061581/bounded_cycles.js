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

function check(limit, print) {
  // One credited, independently checked factor for each exceptional Fermat number.
  const fermatFactors = new Map([
    [32, 6700417n], [64, 274177n], [128, 59649589127497217n],
    [256, 1238926361552897n], [512, 2424833n], [1024, 45592577n],
    [2048, 319489n], [4096, 114689n]
  ]);
  let tested = 0, matches = 0, primes = 0;
  let largestPrime = 0n;
  const composites = [];
  for (let c = 1; c <= limit; c++) {
    const size = BigInt(c);
    const valuation = (size & -size).toString(2).length - 1;
    for (let x = 1; x <= c - valuation; x++) {
      tested++;
      const n = (size << BigInt(x)) + 1n;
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
      const residue = modularPower(10n, n - 1n, n);
      if (residue === 1n) throw Error("Composite counterexample: " + n);
      const name = fermat ? "F" + Math.log2(c) : n.toString();
      composites.push([c, x, name, factor.toString(), fermat ? "residue differs from 1" : residue.toString()]);
    }
  }
  print("Cycle length bound: " + limit);
  print("Admissible exponent pairs: " + tested);
  print("Exact cycle matches: " + matches);
  print("Trial-division-certified primes: " + primes + ", largest " + largestPrime);
  print("Composite exclusions (c, x, n, divisor, 10^(n-1) mod n):");
  for (const row of composites) print(row.join(" "));
}

if (typeof module !== "undefined" && require.main === module) {
  check(Number(process.argv[2] || 2048), console.log);
}
