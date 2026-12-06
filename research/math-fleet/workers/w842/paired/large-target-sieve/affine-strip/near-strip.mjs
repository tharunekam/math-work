const lastExplicitPrime = 41;
const finitePrimeLimit = 47;

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function isPrime(n) {
  if (!Number.isInteger(n) || n < 2) return false;
  for (let d = 2; d * d <= n; d++) {
    if (n % d === 0) return false;
  }
  return true;
}

const primes = Array.from({ length: finitePrimeLimit + 1 }, (_, i) => i).filter(isPrime);
const divisors = Array.from({ length: finitePrimeLimit + 1 }, (_, a) =>
  primes.filter(p => p <= a)
);

function windowCertificate(a) {
  const small = primes.filter(p => p < a && p <= 11);
  const middle = primes.filter(p => 11 < p && p < a);
  const period = small.reduce((product, p) => product * p, 1);
  const coprime = Array.from({ length: period }, (_, i) =>
    Number(small.every(p => i % p !== 0))
  );
  const cache = new Map();

  function extrema(width) {
    if (cache.has(width)) return cache.get(width);
    let count = 0;
    for (let i = 0; i < width; i++) count += coprime[i % period];
    let min = count;
    let max = count;
    for (let i = 0; i < period; i++) {
      count += coprime[(i + width) % period] - coprime[i];
      min = Math.min(min, count);
      max = Math.max(max, count);
    }
    const result = { min, max };
    cache.set(width, result);
    return result;
  }

  for (let W = 1; W <= 2048; W++) {
    const minimum = extrema(W).min;
    const exclusions = middle.reduce((count, p) =>
      count + extrema(Math.ceil(W / p)).max, 0
    );
    if (minimum > exclusions) return { W, period, minimum, exclusions };
  }
  throw new Error("No certified wheel width at " + a);
}

function buildStrata(ratio) {
  let preceding = 1;
  const rows = [];
  for (const a of primes.filter(p => ratio < p && p <= lastExplicitPrime)) {
    const wheel = windowCertificate(a);
    const width = a * wheel.W;
    let fixedPrime = width;
    while (!isPrime(fixedPrime)) fixedPrime++;
    let cutoff;
    if (ratio === 2) {
      cutoff = Math.max(3 * (width + 1) + 1, (2 * a + 1) * width + 2, 32 * a);
    } else {
      cutoff = Math.max(
        a * fixedPrime + width + 2,
        Math.ceil(a * (1 + width) / (a - ratio)),
        3 * (width + 1),
        width + a + 2
      );
      assert(fixedPrime * fixedPrime >= 16 * a * a, "square capacity");
    }
    rows.push({ a, ...wheel, fixedPrime, cutoff, preceding });
    preceding *= a;
    assert(Number.isSafeInteger(preceding), "prime product exceeds integer precision");
  }
  return rows;
}

function nextPrimeTable(limit) {
  const table = new Uint32Array(limit + 1);
  let next = limit;
  while (!isPrime(next)) next++;
  for (let k = limit; k >= 0; k--) {
    if (isPrime(k)) next = k;
    table[k] = next;
  }
  return table;
}

const nextPrime = nextPrimeTable(65_536);

function findWitness(m, g, a, width) {
  const c = m + g;
  const high = Math.floor((c - 2) / a);
  const low = Math.max(1, high - width + 1);
  for (let b = high; b >= low; b--) {
    const L = a * b - g;
    if (L <= b) break;
    const r = c - 1 - a * b;
    const minPrime = Math.max(2, r - 1, Math.ceil(Math.sqrt(b)));
    assert(minPrime < nextPrime.length, "finite witness prime table exhausted");
    const q = nextPrime[minPrime];
    if (a * q >= L) {
      // Once r sets the prime floor, further decreasing b increases r and decreases L.
      if (minPrime === r - 1) break;
      continue;
    }
    if (divisors[a].every(p => L % p !== 0)) return { a, b, q };
  }
  return null;
}

// Recompute all graph conditions from the actual witness, including primality
// and the factorial coprimality test using every integer through a.
function verifyWitness(c, m, witness) {
  const { a, b, q } = witness;
  const r = c - 1 - a * b;
  const L = m - 1 - r;
  if (!(a >= 2 && b >= 1 && r >= 1 && r <= q + 1 &&
        b <= q * q && b < L && a * q < L && L === a * b - (c - m))) {
    throw new Error("Invalid graph parameters at " + [c, m, a, b, q]);
  }
  if (!isPrime(q)) throw new Error("Composite field size");
  for (let d = 2; d <= a; d++) {
    if (L % d === 0) throw new Error("Forbidden divisor");
  }
}

function recordWitness(checksum, values) {
  for (let value of values) {
    do {
      const part = value % 128;
      value = Math.floor(value / 128);
      checksum = Math.imul(checksum ^ (part + (value ? 128 : 0)), 16777619) >>> 0;
    } while (value);
  }
  return checksum;
}

export function checkStrip(ratio) {
  assert(ratio === 2 || ratio === 10, "Supported ratios are 2 and 10");
  const lower = ratio === 10 ? 1501 : 3;
  const result = [];
  let checksum = 2166136261;
  let passed = 0;
  let exceptions = 0;
  let largestException = 0;
  for (const row of buildStrata(ratio)) {
    const { a, W, preceding, cutoff } = row;
    let primary = 0;
    let alternate = 0;
    let failed = 0;
    let lastException = null;
    let expected = 0;
    for (let m = Math.max(lower, Math.ceil(preceding / (ratio - 1)));
         m < cutoff; m++) {
      const gLimit = (ratio - 1) * m;
      expected += Math.floor(gLimit / preceding) - Math.floor(gLimit / (preceding * a));
      for (let g = preceding; g <= gLimit; g += preceding) {
        if (g % a === 0) continue;
        let witness = findWitness(m, g, a, W);
        if (witness) primary++;
        else if (ratio === 10) {
          for (let other = 2; other <= finitePrimeLimit && !witness; other++) {
            witness = findWitness(m, g, other, 1000);
          }
          if (witness) alternate++;
        }
        if (!witness) {
          failed++;
          lastException = [m, g];
          largestException = Math.max(largestException, m);
          continue;
        }
        const c = m + g;
        verifyWitness(c, m, witness);
        checksum = recordWitness(checksum, [m, g, witness.a, witness.b, witness.q]);
      }
    }
    assert(primary + alternate + failed === expected, "coverage cardinality");
    passed += primary + alternate;
    exceptions += failed;
    result.push({ ...row, expected, primary, alternate, failed, lastException });
  }
  if (ratio === 10) assert(exceptions === 0, "remaining ratio-ten pairs");
  if (ratio === 2) assert(largestException === 1250, "ratio-two cutoff");
  return { ratio, lower, passed, exceptions, largestException,
    witnessChecksumFNV1a32: checksum.toString(16).padStart(8, "0"), strata: result };
}

function largePrimeBase() {
  const a = 43;
  const preceding = primes.filter(p => 10 < p && p < a)
    .reduce((product, p) => product * BigInt(p), 1n);
  const primeCount = primes.filter(p => p < a).length;
  const W = BigInt(primeCount + 1) * 2n ** BigInt(primeCount) + 1n;
  const required = 9n * 8n * BigInt(a * a) * W;
  assert(preceding > required, "initial large-prime induction inequality");
  return { firstPrime: a, primeCount, width: String(W), precedingProduct: String(preceding),
    requiredProduct: String(required) };
}

export function run() {
  return { largePrimeBase: largePrimeBase(), ratioTwo: checkStrip(2), ratioTen: checkStrip(10) };
}

if (typeof process !== "undefined" && process.argv[1] &&
    import.meta.url === new URL(process.argv[1], "file://").href) {
  console.log(JSON.stringify(run(), null, 2));
}
