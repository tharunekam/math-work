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

function verifyPrescribedPrefixes() {
  const p = 37, q = p - 1;
  let generator = 2;
  function residues(g) {
    const values = [];
    let x = 1;
    for (let i = 0; i < q; i++) {
      values.push(x);
      x = x * g % p;
    }
    return values;
  }
  while (new Set(residues(generator)).size !== q) generator++;
  const powers = residues(generator);
  const block = powers.map((v, i) => {
    let x = i;
    while (x % p !== v) x += q;
    return x;
  });
  const sidon = points => {
    const sums = new Set();
    for (let i=0; i<points.length; i++) for (let j=0; j<=i; j++) {
      const v = points[i]+points[j];
      if (sums.has(v)) return false;
      sums.add(v);
    }
    return true;
  };
  assert(sidon(block), "prime block");
  let cases = 0;
  for (let B = 0; B <= 12; B++) for (let mask = 0; mask < 2**B; mask++) {
    const P = Array.from({length:B}, (_,i)=>i+1).filter(x=>mask>>(x-1)&1);
    if (!sidon(P)) continue;
    const forbidden = new Set();
    for (const x of P) for (const y of P) if (x<y) forbidden.add(y-x);
    const L = 2*B + p*p + 1;
    const remove = new Set();
    for (const x of block) for (const y of block) if (x<y && forbidden.has(y-x)) remove.add(y);
    const high = block.filter(x=>!remove.has(x)).slice(0,16-P.length).map(x=>L+x);
    const all = P.concat(high);
    assert(all.length===16 && sidon(all), "exact calibrated mass");
    assert(all.filter(x=>x<=B).join(",")===P.join(","), "fixed initial membership");
    const t = 1n << BigInt(4+B+P.length), m = BigInt(P.length);
    assert(m<=t && BigInt(B)<=t && m*(m-1n)/2n<=t**4n, "loss budget");
    assert(2n*BigInt(B) + 72n*t**8n + 1n <= 128n*t**14n, "first stage radius");
    cases++;
  }
  return { cases, prime: p, primitiveRoot: generator, finalCardinality: 16 };
}

console.log(JSON.stringify({ ...verifyPowerScales(), primeStages: verifyPrimeStages(),
  prescribedPrefixes: verifyPrescribedPrefixes() }, null, 2));

