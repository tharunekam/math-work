// Exact phase-grid and dense prime checks for the W125 H2 endpoint theorem.
// Run with Node.js, without dependencies: node grid-and-primes.mjs
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function histogram(digits) {
  const counts = Array(10).fill(0);
  for (const digit of digits) counts[digit]++;
  return counts;
}

function hasAlignment(n, m) {
  for (let inputOffset = 0; inputOffset < 100; inputOffset++) {
    const edges = Array.from({length: n}, (_, index) => {
      const pair = Math.floor((100 * index + inputOffset) / n);
      return Math.abs(Math.floor(pair / 10) - pair % 10);
    });
    const inputCounts = histogram(edges);
    for (let outputOffset = 0; outputOffset < 10; outputOffset++) {
      const digits = Array.from({length: m}, (_, index) =>
        Math.floor((10 * index + outputOffset) / m));
      const counts = histogram(digits);
      if (counts.some((count, digit) => count * (n / m) !== inputCounts[digit])) continue;
      for (let slope = 1; slope <= m; slope++) {
        if (gcd(slope, m) !== 1) continue;
        for (let offset = 0; offset < m; offset++) {
          if (edges.every((digit, index) => digit === digits[(slope * index + offset) % m])) return true;
        }
      }
    }
  }
  return false;
}

function survivingGrids() {
  const result = [];
  for (let n = 2; n < 100; n++) {
    if (gcd(n, 10) !== 1) continue;
    for (let m = 1; m <= n; m++) {
      if (n % m === 0 && hasAlignment(n, m)) result.push([n, m]);
    }
  }
  return result;
}

function powerMod(base, exponent, modulus) {
  let answer = 1n;
  while (exponent > 0n) {
    if (exponent % 2n) answer = answer * base % modulus;
    base = base * base % modulus;
    exponent /= 2n;
  }
  return answer;
}

function wieferichPrimes(limit) {
  const composite = new Uint8Array(Math.ceil(limit / 2));
  for (let p = 3; p * p <= limit; p += 2) {
    if (composite[p >> 1]) continue;
    for (let n = p * p; n <= limit; n += 2 * p) composite[n >> 1] = 1;
  }
  let primes = 1; // Include 2 in the prime count.
  const hits = [];
  for (let p = 3; p <= limit; p += 2) {
    if (composite[p >> 1]) continue;
    primes++;
    const modulus = BigInt(p);
    if (powerMod(10n, modulus - 1n, modulus * modulus) === 1n) hits.push(p);
  }
  return {limit, primes, hits};
}

function distinctPrimeFactors(n) {
  const factors = [];
  for (let d = 2; d * d <= n; d++) {
    if (n % d) continue;
    factors.push(d);
    do n /= d; while (n % d === 0);
  }
  if (n > 1) factors.push(n);
  return factors;
}

function certifyOrders() {
  const orders = [[3, 1], [487, 486], [56598313, 56598312]];
  for (const [p, d] of orders) {
    const prime = BigInt(p), modulus = prime * prime;
    if (powerMod(10n, BigInt(d), modulus) !== 1n) throw Error("order is not a multiple");
    for (const q of distinctPrimeFactors(d)) {
      if (powerMod(10n, BigInt(d / q), modulus) === 1n) throw Error("order is not minimal");
    }
    if (p !== 3 && powerMod(10n, prime - 1n, prime ** 3n) === 1n) throw Error("unexpected valuation");
  }
  return orders;
}

const grids = survivingGrids();
const sieved = wieferichPrimes(56598313);
const orders = certifyOrders();
if (JSON.stringify(grids) !== "[[3,1],[9,1]]") throw Error("grid result changed");
if (sieved.primes !== 3371851 || String(sieved.hits) !== "3,487,56598313") throw Error("prime result changed");
console.log(JSON.stringify({grids, sieved, orders}, null, 2));
