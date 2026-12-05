// Finite local and integer checks for the cubic polynomial multiplicity notes.

function residueHistogram(q, polynomial) {
  const r = Array(q).fill(0);
  for (let x = 0; x < q; x++) {
    const n = BigInt(q), z = polynomial(BigInt(x));
    const y = Number((z % n + n) % n);
    r[y]++;
  }
  return r;
}

function ternaryAll(r) {
  const q = r.length, pairs = Array(q).fill(0), triples = Array(q).fill(0);
  for (let i = 0; i < q; i++) for (let j = 0; j < q; j++) pairs[(i + j) % q] += r[i] * r[j];
  for (let i = 0; i < q; i++) for (let j = 0; j < q; j++) triples[(i + j) % q] += pairs[i] * r[j];
  return triples;
}

function nonPureChecks() {
  const primes = [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89];
  const polynomials = [[1, 0, 1, 0], [2, 1, 0, 7], [3, -4, 7, -9], [4, 10, -3, 2]];
  let tested = 0;
  for (const [a, b, c, d] of polynomials) {
    const coeffs = [a, b, c, d].map(BigInt);
    const P = x => coeffs.reduce((value, coefficient) => value * x + coefficient, 0n);
    for (const p of primes) {
      if (a * (3 * a * c - b * b) % p === 0) continue;
      const r = residueHistogram(p, P), counts = ternaryAll(r);
      if (r.every(x => x === 1)) throw new Error("Unexpected cubic permutation");
      if (counts.some(n => n % p !== 0)) throw new Error("Ternary residue count is not divisible by p");
      if (Math.max(...counts) < p * p + p) throw new Error("The excess residue is missing");
      tested++;
    }
  }
  const P = x => x * x * x + x;
  const ps = [5, 11, 17];
  const local = ps.map(p => Math.max(...ternaryAll(residueHistogram(p, P))));
  const q = ps.reduce((u, v) => u * v, 1);
  const exact = Math.max(...ternaryAll(residueHistogram(q, P)));
  if (exact !== local.reduce((u, v) => u * v, 1)) throw new Error("CRT factorization fails");
  return { tested, crtModulus: q, localMaxima: local, crtMaximum: exact };
}

function pureChecks() {
  return [5, 11, 17].map(p => {
    const q = p ** 3, r = residueHistogram(q, x => x ** 3n);
    let zero = 0;
    for (let x = 0; x < q; x++) {
      if (!r[x]) continue;
      for (let y = 0; y < q; y++) zero += r[x] * r[y] * r[(2 * q - x - y) % q];
    }
    const expected = 2 * p ** 6 - p ** 4;
    if (zero !== expected) throw new Error("Incorrect count at the singular prime-cube residue");
    return {p, modulus: q, representationsOfZero: zero};
  });
}

function explicitChecks() {
  let cases = 0;
  for (let A = 1; A <= 12; A++) for (let B = -12; B <= 12; B++) {
    const a = BigInt(A), b = BigInt(B), k = 20n, S = b - 1n + 3n * a * k;
    const P = z => a * z ** 3n + b * z ** 2n - 7n * z + 13n;
    for (let n = 2n; n <= 8n; n++) {
      const x = S + 2n + 12n * a * n;
      const w = 3n * a + 2n * S + k + 2n * (S + 2n) * n + 12n * a * n ** 2n;
      const u = w - 6n * a - 3n * S;
      if (P(u + x) + P(u - x) + P(w) !== P(u + x + 2n * S) + P(u - x + 2n * S) + P(w - 4n * S)) {
        throw new Error("Explicit polynomial identity fails");
      }
      cases++;
    }
  }
  return cases;
}

console.log(JSON.stringify({nonPure: nonPureChecks(), pure: pureChecks(), explicit: explicitChecks()}));
