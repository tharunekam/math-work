// Independently reproduce the single-modulus sieve using exact integers.
// Run with Node.js: node check-sieve.mjs
function primesThrough(limit) {
  const primes = [];
  for (let n = 2; n <= limit; n++) {
    if (!primes.some(p => p * p <= n && n % p === 0)) primes.push(n);
  }
  return primes;
}

function mod(x, m) {
  return ((x % m) + m) % m;
}

function inverse(a, m) {
  let x = 1n, y = 0n, b = m;
  while (b !== 0n) {
    const q = a / b;
    [a, b] = [b, a % b];
    [x, y] = [y, x - q * y];
  }
  if (a !== 1n) throw new Error("Modular inverse does not exist");
  return mod(x, m);
}

function parameters(prime, g, primes) {
  const lowerPrimes = primes.filter(q => q < prime);
  const small = new Map([[3,2], [5,6], [7,6], [11,6], [13,6], [17,6], [19,30], [23,210]]);
  if (prime < 29) {
    const M = BigInt(small.get(prime));
    return {M, exceptions: lowerPrimes.filter(q => M % BigInt(q) !== 0n), lowerPrimes};
  }
  let exceptions;
  if (prime <= 44) exceptions = [13, 17, 19, 23];
  else if (prime <= 205) exceptions = [31, 37, 41, 43];
  else if (prime < 512) exceptions = [181, 191, 193, 197];
  else {
    const n = Math.floor((prime - 1) / 16);
    exceptions = [1, 2, 4, 8].map(k => primes.find(q => k * n < q && q < 2 * k * n));
  }
  if (exceptions.some(q => !q || q < 5 || q >= prime) || new Set(exceptions).size !== 4) {
    throw new Error("The four primes are invalid");
  }
  const product = exceptions.reduce((value, q) => value * BigInt(q), 1n);
  const p = BigInt(prime);
  if (product < 48n * p * p || g % product !== 0n) throw new Error("Four-prime product bound failed");
  return {M: 2n * g / product, exceptions, lowerPrimes};
}

function checkGap(p, g, offset, M, exceptions, lowerPrimes) {
  const c = 2n * g + offset, m = g + offset;
  const r = (c - 1n) % p;
  const h0 = mod((m - 2n - r) * inverse(p, M), M);
  const N = M * BigInt(exceptions.length + 1);
  for (let j = 0; j <= exceptions.length; j++) {
    const h = h0 + M * BigInt(j);
    const d = r + p * h;
    const z = m - 1n - d;
    if (exceptions.some(q => z % BigInt(q) === 0n)) continue;
    if (h >= N || mod(z, M) !== mod(1n, M)) throw new Error("Single-modulus constraints failed");
    if (lowerPrimes.some(q => z % BigInt(q) === 0n) || z % p === 0n) {
      throw new Error("The selected cofactor has a prohibited divisor");
    }
    const b = (c - 1n - d) / p;
    let L = b / 3n;
    if (L % 2n === 0n) L--;
    const e = b - 3n * L;
    const slackLeft = m - b - d - 1n;
    const slackRight = m - p * (L + e) - d - 1n;
    if (!(d <= L && 0n <= e && e <= 5n && L > 0n && c === p * b + d + 1n &&
          slackLeft > 0n && slackRight > 0n)) throw new Error("Triangle fit failed");
    return {j, slack: slackLeft < slackRight ? slackLeft : slackRight};
  }
  throw new Error("Five-candidate sieve exhausted");
}

function main() {
  const primes = primesThrough(1091), odd = primes.filter(p => p !== 2);
  const multipliers = [1, 2, 3, 4, 6, 35, 3780, 65537, 99991, 1234567];
  let tests = 0, large = 0, maxDigits = 0, minSlack = null, primorial = 1n;
  const histogram = [0, 0, 0, 0, 0], examples = [];
  for (const prime of odd) {
    const p = BigInt(prime);
    for (const mult of multipliers) {
      const g = primorial * BigInt(mult);
      if (g % p === 0n) continue;
      const {M, exceptions, lowerPrimes} = parameters(prime, g, primes);
      const N = M * BigInt(exceptions.length + 1);
      if (g < 4n * p * p * (N + 1n)) continue;
      for (let u = 0n; u <= 2n; u++) {
        const {j, slack} = checkGap(p, g, u, M, exceptions, lowerPrimes);
        tests++;
        if (prime >= 29) large++;
        histogram[j]++;
        maxDigits = Math.max(maxDigits, String(g).length);
        if (minSlack === null || slack < minSlack) minSlack = slack;
        if ([29, 47, 211, 521, 1091].includes(prime) && mult === 1 && u === 0n) {
          examples.push({p: prime, g_digits: String(g).length, selected_primes: exceptions, escape_index: j});
        }
      }
    }
    primorial *= p;
  }
  return {largest_least_missing_prime: odd[odd.length - 1], full_parameter_checks: tests,
    large_prime_checks: large, max_gap_digits: maxDigits, escape_index_counts: histogram,
    minimum_positive_size_slack: String(minSlack), examples};
}

console.log(JSON.stringify(main(), null, 2));
