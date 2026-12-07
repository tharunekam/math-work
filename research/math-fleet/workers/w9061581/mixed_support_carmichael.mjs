import {readFileSync} from 'node:fs';

// Preserve large integer factors in the existing JSON certificates exactly.
const rawData = readFileSync(new URL('./small_semiprime_factors.json', import.meta.url), 'utf8');
const data = JSON.parse(rawData.replace(/(?<=[\s\[,])(\d+)(?=[\s,\]])/g, '"$1"'));

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function powmod(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent % 2n === 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}
function failUnless(condition, message) {
  if (!condition) throw Error(message);
}
function oddPart(n) {
  while (n % 2n === 0n) n /= 2n;
  return n;
}
function firstReturn(n) {
  let s = 1n, count = 0n;
  do {
    s = oddPart(s + n);
    ++count;
  } while (s !== 1n);
  return count;
}
function powerOfTwo(n) {
  return n > 0n && (n & (n - 1n)) === 0n;
}
function orderFromFactors(p, factors) {
  let order = p - 1n;
  for (const f of factors) {
    while (order % f === 0n && powmod(2n, order / f, p) === 1n) order /= f;
  }
  return order;
}
function trialFactors(n) {
  const result = [];
  for (let d = 2n; d * d <= n; ++d) {
    if (n % d !== 0n) continue;
    result.push(d);
    do { n /= d; } while (n % d === 0n);
  }
  if (n > 1n) result.push(n);
  return result;
}
function checkThreePrimes() {
  const P = 5000, Q = 2 * P * P + 2;
  const composite = new Uint8Array(Q + 1);
  composite[0] = composite[1] = 1;
  for (let p = 2; p * p <= Q; ++p) {
    if (composite[p]) continue;
    for (let j = p * p; j <= Q; j += p) composite[j] = 1;
  }
  function isPrime(n) {
    if (n <= Q) return !composite[n];
    if (n % 2 === 0) return false;
    for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return false;
    return true;
  }
  function gcdSmall(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
  }
  const lcm = (a, b) => (a / gcd(a, b)) * b;
  const counts = {total: 0, dividesFive: 0, lambdaExcludes: 0, orderExcludes: 0, direct: 0};
  const exceptions = [];
  let sum = 0n;
  for (let p = 3; p <= P; p += 2) {
    if (composite[p]) continue;
    const divisors = [];
    for (let g = 1; g < p; ++g) if ((p - 1) % g === 0) divisors.push(g);
    for (let b = 1; b < 2 * p; ++b) {
      for (const g of divisors) {
        const d = g * b, q = d + 1;
        if (q <= p || composite[q] || gcdSmall(d, p - 1) !== g) continue;
        // Here b | p+k, and 0 < k < p.
        for (let k = (b - p % b) % b || b; k < p; k += b) {
          const numerator = p * q - 1;
          if (numerator % k !== 0) continue;
          const r = 1 + numerator / k;
          if (r <= q || r % 2 === 0) continue;
          if ((p * (r % d) - 1) % d !== 0) continue;
          if (((q % (p - 1)) * (r % (p - 1)) - 1) % (p - 1) !== 0) continue;
          if (!isPrime(r)) continue;
          const factors = [p, q, r].map(BigInt);
          const n = factors.reduce((acc, prime) => acc * prime, 1n);
          sum += n;
          ++counts.total;
          failUnless(!powerOfTwo(n + 1n), 'Mersenne survivor ' + n);
          if (factors.includes(5n)) { ++counts.dividesFive; continue; }
          const odd = oddPart(n - 1n);
          const lambda = factors.map(prime => prime - 1n).reduce(lcm, 1n);
          if (odd >= lambda) { ++counts.lambdaExcludes; continue; }
          const t = factors.map(prime => orderFromFactors(prime, trialFactors(prime - 1n))).reduce(lcm, 1n);
          if (odd >= t) { ++counts.orderExcludes; continue; }
          const c = firstReturn(n);
          failUnless((n - 1n) % c !== 0n || !powerOfTwo((n - 1n) / c) || n - 1n <= c, 'Cycle survivor ' + n);
          exceptions.push([n, t, c].map(String));
          ++counts.direct;
        }
      }
    }
  }
  failUnless(counts.total === 4599 && counts.dividesFive === 3 && counts.lambdaExcludes === 4590 &&
    counts.orderExcludes === 4 && counts.direct === 2, 'Unexpected enumeration counts');
  failUnless(sum === 25506165276999980401475n, 'Unexpected sum of all three-prime Carmichael numbers');
  return {counts, sum: String(sum), exceptions};
}
function checkMixedSupport(data) {
  const entries = data.repunit_factors, certs = data.prime_certificates;
  const proved = new Set();
  function provePrime(q) {
    if (proved.has(String(q))) return;
    if (q < 10000n) {
      failUnless(q >= 2n && trialFactors(q).length === 1 && trialFactors(q)[0] === q, 'Trial division ' + q);
    } else {
      const [aText, factors] = certs[String(q)];
      const a = BigInt(aText);
      checkFactors(q - 1n, factors);
      failUnless(powmod(a, q - 1n, q) === 1n, 'Fermat certificate ' + q);
      for (const [f] of factors) failUnless(powmod(a, (q - 1n) / BigInt(f), q) !== 1n, 'Order certificate ' + q);
    }
    proved.add(String(q));
  }
  function checkFactors(value, factors) {
    const seen = new Set();
    let product = 1n;
    for (const [qText, eText] of factors) {
      const q = BigInt(qText), e = BigInt(eText);
      failUnless(e > 0n && !seen.has(qText), 'Invalid factor list');
      seen.add(qText);
      provePrime(q);
      product *= q ** e;
    }
    failUnless(value === product, 'Incomplete prime factorization ' + value);
  }
  function ord2(q) {
    const factors = q < 10000n ? trialFactors(q - 1n) : certs[String(q)][1].map(([f]) => BigInt(f));
    return orderFromFactors(q, factors);
  }
  function countWord(n, t) {
    let parityCount = 0n, residue = 1n;
    while (t > 0n) {
      const width = t < 4096n ? t : 4096n;
      const block = residue << width;
      const digits = (block / n).toString(16);
      let count = 0;
      for (let j = 0; j < digits.length; ++j) {
        const h = parseInt(digits[j], 16);
        count += [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4][h];
      }
      parityCount += BigInt(count);
      residue = block % n;
      t -= width;
    }
    failUnless(residue === 1n, 'Incorrect doubling order');
    return parityCount;
  }
  const checkCycle = (n, c) => failUnless((n - 1n) % c !== 0n || !powerOfTwo((n - 1n) / c) || n - 1n <= c, 'Cycle survivor ' + n);
  const stats = {bases: 0, qAboveP: 0, squarefreeDecimal: 0, range: 0, sign: 0, direct: 0};
  const nonsquarefree = [];
  for (let p = 3n; p <= 97n; p += 2n) {
    if (p === 5n || trialFactors(p)[0] !== p) continue;
    const factors = entries[String(p)];
    checkFactors(10n ** (p - 1n) - 1n, factors);
    ++stats.bases;
    if (p === 3n) {
      failUnless(powmod(10n, 2n, 9n) === 1n && powmod(10n, 2n, 27n) !== 1n, '3-adic lift');
    } else {
      failUnless(powmod(10n, p - 1n, p * p) !== 1n, 'Repeated small prime ' + p);
    }
    for (const [qText, e] of factors) {
      const q = BigInt(qText);
      if (q <= p) continue;
      ++stats.qAboveP;
      failUnless(BigInt(e) === 1n, 'Repeated larger prime ' + q);
      const n = p * q;
      failUnless(!powerOfTwo(n + 1n), 'Mersenne candidate ' + n);
      if (powmod(10n, n - 1n, n) !== 1n) continue;
      ++stats.squarefreeDecimal;
      const dp = ord2(p), dq = ord2(q), t = dp / gcd(dp, dq) * dq;
      if (oddPart(n - 1n) >= t) { ++stats.range; continue; }
      if (t % 2n === 0n && powmod(2n, t / 2n, n) === n - 1n) {
        checkCycle(n, t / 2n);
        ++stats.sign;
      } else {
        checkCycle(n, countWord(n, t));
        ++stats.direct;
      }
    }
  }
  const squaredThree = [['3', '2'], ['11', '1'], ['73', '1'], ['101', '1'], ['137', '1']];
  checkFactors(10n ** 8n - 1n, squaredThree);
  for (const [qText] of squaredThree.slice(1)) {
    const n = 9n * BigInt(qText), c = firstReturn(n);
    failUnless(powmod(10n, n - 1n, n) === 1n && !powerOfTwo(n + 1n), '9q branch ' + n);
    checkCycle(n, c);
    nonsquarefree.push([String(n), String(c)]);
  }
  failUnless(stats.bases === 23 && stats.qAboveP === 149 && proved.size === 227, 'Unexpected factor certificate totals');
  return {stats, certifiedPrimes: proved.size, nonsquarefree};
}

console.log(JSON.stringify({mixed: checkMixedSupport(data), carmichael: checkThreePrimes()}, null, 2));
