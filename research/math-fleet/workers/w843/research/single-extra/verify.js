"use strict";

function requireFact(condition, label) {
  if (!condition) throw new Error(label);
}

function isPrime(n) {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) {
    if (n % d === 0) return false;
  }
  return true;
}

function powerOfTwo(n) {
  return 2n ** BigInt(n);
}

function floorLog2(n) {
  return BigInt(n).toString(2).length - 1;
}

function order(j, shifted) {
  const offset = shifted ? Math.max(0, j - 1) : j;
  return 4 + 2 * Math.floor(offset / 2);
}

function checkRanks() {
  for (let m = 0; m <= 128; m++) {
    const M = powerOfTwo(m);
    let paired = 0n, shifted = 0n;
    for (let j = 0; j < m; j++) {
      const weight = powerOfTwo(m - j);
      paired += BigInt(order(j, false)) * weight;
      shifted += BigInt(order(j, true)) * weight;
    }
    requireFact(3n*paired + BigInt(28 + 6*m - 2*(m%2)) === 28n*M, "paired identity");
    if (m >= 1) {
      requireFact(3n*shifted + BigInt(22 + 6*m) === 26n*M + BigInt(2*((m-1)%2)), "shifted identity");
    }
    if (m >= 2) {
      requireFact(3n*(paired - 6n*M) <= 10n*M, "paired tail");
      requireFact(3n*(shifted - 6n*M) <= 8n*M, "shifted tail");
    }
  }
}

function addPrime(blocks, p) {
  let j = 0;
  while (2 ** (2 ** (j + 1)) < p) j++;
  const x = BigInt(p), block = blocks[j], previous = block.ranks;
  // All elementary symmetric polynomials have the common denominator ∏p.
  block.ranks = Array.from({length: 12}, (_, k) =>
    x * (previous[k] ?? 0n) + (k === 0 ? 0n : previous[k-1] ?? 0n));
  block.denominator *= x;
  block.densityNumerator *= x - 1n;
}

function relativeError(blocks, m) {
  let numerator = 0n, denominator = 1n;
  for (let j = 0; j < m; j++) {
    const block = blocks[m-1-j], r = order(j, true);
    requireFact(r + 1 < 12, "rank outside stored range");
    let upper = 0n;
    for (let k = 0; k <= r; k++) {
      upper += (k % 2 ? -1n : 1n) * (block.ranks[k] ?? 0n);
    }
    requireFact(upper > 0n && upper >= block.densityNumerator, "even upper envelope");
    requireFact(5n * block.densityNumerator >= block.denominator, "one fifth density");
    numerator = numerator * upper + (block.ranks[r+1] ?? 0n) * denominator;
    denominator *= upper;
  }
  requireFact(128n * numerator <= 127n * denominator, "relative truncation budget");
  return {numerator, denominator};
}

function checkModulus(x, m, shifted, qNumerator, qDenominator) {
  let core = 2n, exceptional = 1n;
  for (let j = 0; j < m; j++) {
    const scale = powerOfTwo(powerOfTwo(m-j));
    const cap = x < scale ? x : scale;
    core *= cap ** BigInt(order(j, shifted));
    if (cap > exceptional) exceptional = cap;
  }
  const D = core * exceptional;
  const cube = shifted ? powerOfTwo(19)*x**43n : powerOfTwo(23)*x**47n;
  const H = shifted ? powerOfTwo(15)*x**15n : powerOfTwo(14)*x**16n;
  requireFact(D**3n <= cube, "cubed modulus");
  requireFact(H*qNumerator > (shifted ? 128n : 16n)*D*qDenominator, "strict survivor margin");
}

function checkJacobsthalBounds() {
  checkRanks();
  let qNumerator = 1n, qDenominator = 1n;
  let largestNumerator = 0n, largestDenominator = 1n, largestCutoff = 0;
  let primes = 0, checks = 0;
  const blocks = [];
  for (let n = 2; n <= 4096; n++) {
    const x = BigInt(n), m = floorLog2(floorLog2(n) + 1) + 1;
    while (blocks.length < m) {
      blocks.push({denominator: 1n, densityNumerator: 1n, ranks: [1n]});
    }
    if (isPrime(n)) {
      qNumerator *= x - 1n;
      qDenominator *= x;
      if (n > 2) {
        addPrime(blocks, n);
        primes++;
      }
    }
    requireFact(108n*x*qNumerator**3n >= qDenominator**3n, "cube wheel density");
    requireFact(4n*x*qNumerator**2n >= qDenominator**2n, "square wheel density");
    const error = relativeError(blocks, m);
    checks += m;
    if (error.numerator * largestDenominator > largestNumerator * error.denominator) {
      largestNumerator = error.numerator;
      largestDenominator = error.denominator;
      largestCutoff = n;
    }
    checkModulus(x, m, false, qNumerator, qDenominator);
    checkModulus(x, m, true, qNumerator, qDenominator);
  }
  for (let k = 1n; k <= 1024n; k++) {
    const a = 6n*k;
    requireFact((a-4n)*(a-2n) >= (a-5n)*(a-1n), "six-site pair");
    requireFact((a-2n)**3n >= (a-4n)*(a-1n)**2n, "left Bernoulli");
    requireFact(a**3n >= (a-2n)*(a+1n)**2n, "right Bernoulli");
  }
  requireFact(13365n*128n < 127n*13568n, "factorial budget");
  requireFact(68n**51n < 5n**32n*25n**51n, "exponential estimate");
  return {
    status: "EXACT_ARITHMETIC_PASSED",
    paired_identities: 129, shifted_identities: 128, cutoffs: 4095,
    local_wheel_pairs: 1024, rational_block_moments: checks, odd_prime_updates: primes,
    worst_error_cutoff: largestCutoff,
    worst_error_floor_ppb: String(1000000000n * largestNumerator / largestDenominator),
    kernel: "PENDING"
  };
}

process.stdout.write(JSON.stringify(checkJacobsthalBounds(), null, 2) + '\n');
