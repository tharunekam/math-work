// Exact integer replay of the Sidon trade-off parameters.
"use strict";

function assert(ok, message) {
  if (!ok) throw new Error(message);
}

function verifyPowerScales() {
  let degreeCases = 0;
  let cardinalityCases = 0;
  for (let a = 4n; a <= 2048n; a++) {
    const t = 1n << a;
    const next = 1n << (3n * a / 2n + 1n);
    assert(4n*t**6n <= next**4n && next**4n <= 16n*t**6n, "fourth-power recurrence");
    assert(2n*t <= next && 1024n*t**14n <= 128n*next**14n, "growth of radii");
    const low = t**4n / 16n;
    const high = t**4n;
    for (const m of new Set([low, low + 1n, (low+high)/2n, high-1n, high])) {
      assert(t**3n <= m && m <= t**4n, "sampling parameter");
      const mass = m+t**6n;
      assert(next**4n <= 16n*mass && mass <= next**4n, "next mass");
      const cap = 1024n*t**14n;
      assert(cap**2n <= (1024n**2n*16n**7n)*m**7n, "all-cutoff exponent");
      assert(cap**3n <= 1024n**3n*mass**7n, "cofinal exponent");
      cardinalityCases++;
    }
    degreeCases++;
  }
  return { degreeCases, cardinalityCases };
}

function isPrime(n) {
  if (n < 2 || n % 2 === 0) return n === 2;
  for (let d = 3; d*d <= n; d += 2) if (n % d === 0) return false;
  return true;
}

function verifyPrimeStages() {
  const records = [];
  for (const a of [4, 5, 6]) {
    const t = 1n << BigInt(a);
    const threshold = 4n*t**7n + 1n;
    let prime = Number(threshold + 2n);
    assert(Number.isSafeInteger(prime), "exact primality input");
    while (!isPrime(prime)) prime += 2;
    const p = BigInt(prime);
    assert(p <= 2n*threshold && 4n*t**7n + 1n <= p-1n, "prime interval");
    assert(p*p <= 144n*t**14n, "CRT block width");
    const old = 128n*t**14n;
    const L = 2n*old+p*p+1n;
    assert(2n*old < L && old+L+p*p < 2n*L, "sum intervals");
    assert(L+p*p <= 1024n*t**14n, "upper radius");
    records.push({ degree: a, prime: prime.toString() });
  }
  return records;
}

console.log(JSON.stringify({ ...verifyPowerScales(), primeStages: verifyPrimeStages() }, null, 2));
