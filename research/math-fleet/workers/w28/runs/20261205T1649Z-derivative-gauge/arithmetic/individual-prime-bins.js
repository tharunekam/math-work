'use strict';

// Enumerate all H^(1/4)-smooth squarefree residuals in the individual-prime
// test at 3/4, H=U^2. All interval, accept/reject and mass arithmetic is exact.
function primesTo(limit) {
  const primes = [];
  for (let candidate = 2; candidate <= limit; ++candidate) {
    let prime = true;
    for (const p of primes) {
      if (p * p > candidate) break;
      if (candidate % p === 0) { prime = false; break; }
    }
    if (prime) primes.push(candidate);
  }
  return primes;
}

function subsetProducts(primes) {
  const products = [[1n, 1n]];
  for (const value of primes) {
    const p = BigInt(value);
    const oldLength = products.length;
    for (let index = 0; index < oldLength; ++index) {
      const [phi, u] = products[index];
      products.push([phi * (p - 1n), u * p]);
    }
  }
  return products;
}

function catalogue(U, direct = false) {
  if (!Number.isSafeInteger(U) || U < 8 || U > 32768) {
    throw Error('U must be an integer between 8 and 32768 for this reference implementation');
  }
  const lower = BigInt(U);
  const H = lower * lower;
  const upper = 5n * lower / 4n;
  const cutoff = Math.floor(Math.sqrt(U));
  const primes = primesTo(cutoff);
  // Every hit requires phi(u)/u > 3/4, so neither 2 nor 3 can divide u.
  const freePrimes = primes.filter(p => p > 3);
  const left = subsetProducts(direct ? freePrimes : freePrimes.filter((_, i) => i % 2 === 0));
  const right = subsetProducts(direct ? [] : freePrimes.filter((_, i) => i % 2 === 1));
  right.sort(([a,b], [c,d]) => {
    const difference = a * d - b * c;
    return difference < 0n ? -1 : difference > 0n ? 1 : 0;
  });
  const count = Array(Number(upper - lower) + 1).fill(0);
  const numerator = Array(count.length).fill(0n);
  const denominator = primes.reduce((product, p) => product * BigInt(p), 1n);
  const phiPrimorial = primes.reduce((product, p) => product * BigInt(p - 1), 1n);

  // For any acceptable v in [lower,upper], r=phi(u)/u must be at least
  // (3/4)*upper/(upper-1) and at most (3/4+1/(16H))*lower/(lower-1).
  const lowNum = 3n * upper, lowDen = 4n * (upper - 1n);
  const highNum = (12n * H + 1n) * lower, highDen = 16n * H * (lower - 1n);
  let tested = 0, hits = 0;
  for (const [a,b] of left) {
    let i = 0;
    if (!direct) {
      let end = right.length;
      while (i < end) {
        const middle = Math.floor((i + end) / 2);
        const [c,d] = right[middle];
        if (a * c * lowDen < b * d * lowNum) i = middle + 1;
        else end = middle;
      }
    }
    for (; i < right.length; ++i) {
      const [c,d] = right[i];
      const phi = a * c, u = b * d;
      if (!direct && phi * highDen > u * highNum) break;
      ++tested;
      const K = 4n * phi - 3n * u;
      if (K <= 0n) continue;
      const v = (4n * phi + K - 1n) / K;
      if (v < lower || v > upper) continue;
      const delta = v * K - 4n * phi;
      if (delta < 0n || 4n * H * delta > u * v) continue;
      const bin = Number(v - lower);
      ++count[bin];
      numerator[bin] += phiPrimorial / phi;
      ++hits;
    }
  }

  const primeBins = primesTo(Number(upper)).filter(p => p >= U);
  if (!primeBins.length) throw Error('no prime in the tested range');
  const missing = primeBins.filter(p => count[p-U] === 0);
  const minimum = primeBins.reduce((v,p) => numerator[p-U] < numerator[v-U] ? p : v);
  const minNum = H * numerator[minimum-U];
  return {minMassPrime:minimum, minScaledNumerator:String(minNum), commonDenominator:String(denominator),
    minScaledApprox:Number(minNum)/Number(denominator), U, H:U*U, smoothCutoff:cutoff,
    freePrimes:freePrimes.length, exactPatterns:String(1n << BigInt(freePrimes.length)),
    tested, hits, integerBins:count.length, emptyIntegerBins:count.filter(n => n === 0).length,
    primeBins:primeBins.length, emptyPrimeBins:missing.length, firstMissingPrime:missing[0] ?? null,
    primeHits:primeBins.reduce((sum,p) => sum + count[p-U],0), bins:count, numerators:numerator};
}

if (typeof require !== 'undefined' && require.main === module) {
  let requested = process.argv.slice(2).map(Number);
  if (!requested.length) requested = [64,128,256,512,1024,2048,4096,8192,16384,20000,24576,28672,32768];
  const rows = requested.map(U => {
    const result = catalogue(U);
    if (U <= 2048) {
      const independent = catalogue(U, true);
      if (independent.bins.join() !== result.bins.join() ||
          independent.numerators.join() !== result.numerators.join()) throw Error('direct mismatch at U=' + U);
    }
    delete result.bins;
    delete result.numerators;
    return result;
  });
  process.stdout.write(JSON.stringify(rows, null, 2) + '\n');
}
