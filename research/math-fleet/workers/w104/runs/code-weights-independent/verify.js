'use strict';

// Enumerate all unordered pairs of nonzero symbols in GF(2^m).
// The two checks (3,5) and (3,7) are evaluated independently at each pair.
// No curve, quartic, ramification calculation, or predicted count enters the enumeration.

function polynomialRemainder(a, b) {
  const degreeB = 31 - Math.clz32(b);
  while (a && 31 - Math.clz32(a) >= degreeB) {
    a ^= b << (31 - Math.clz32(a) - degreeB);
  }
  return a;
}

function polynomialGcd(a, b) {
  while (b) {
    const next = polynomialRemainder(a, b);
    a = b;
    b = next;
  }
  return a;
}

// Any reducible degree-m polynomial has an irreducible factor of degree at most m/2.
function fieldPolynomial(m) {
  if (m === 1) return 3;
  const q = 2 ** m;
  for (let p = q + 1; p < 2 * q; p += 2) {
    let xPower = 2;
    let irreducible = true;
    for (let i = 1; i <= m; i++) {
      let square = 0;
      for (let j = 0; j < m; j++) {
        if (xPower & (1 << j)) square ^= 1 << (2 * j);
      }
      xPower = polynomialRemainder(square, p);
      if (2 * i <= m && polynomialGcd(xPower ^ 2, p) !== 1) {
        irreducible = false;
        break;
      }
    }
    if (irreducible && xPower === 2) return p;
  }
  throw new Error('No irreducible polynomial found at the requested degree.');
}

function weights(m) {
  const q = 2 ** m;
  const modulus = fieldPolynomial(m);
  function multiply(a, b) {
    let product = 0;
    while (b) {
      if (b & 1) product ^= a;
      b >>= 1;
      a <<= 1;
      if (a & q) a ^= modulus;
    }
    return product;
  }

  const cube = new Uint16Array(q);
  const fifth = new Uint16Array(q);
  const seventh = new Uint16Array(q);
  for (let x = 1; x < q; x++) {
    const square = multiply(x, x);
    cube[x] = multiply(square, x);
    fifth[x] = multiply(square, cube[x]);
    seventh[x] = multiply(square, fifth[x]);
  }

  // Partition the first syndrome by its high bits so the two count arrays stay small.
  const width = 2 ** Math.min(m, 21 - m);
  const lowMask = width - 1;
  const groups = Array.from({length: q / width}, () => []);
  for (let x = 1; x < q; x++) groups[Math.floor(cube[x] / width)].push(x);
  const seen5 = new Uint16Array(q * width);
  const seen7 = new Uint16Array(q * width);
  let equal5 = 0;
  let equal7 = 0;
  let pairs = 0;
  for (let high = 0; high < groups.length; high++) {
    seen5.fill(0);
    seen7.fill(0);
    for (let x = 1; x < q; x++) {
      const partners = groups[high ^ Math.floor(cube[x] / width)];
      for (const y of partners) {
        if (y >= x) break;
        const offset = ((cube[x] ^ cube[y]) & lowMask) * q;
        equal5 += seen5[offset + (fifth[x] ^ fifth[y])]++;
        equal7 += seen7[offset + (seventh[x] ^ seventh[y])]++;
        pairs++;
      }
    }
  }
  if (pairs !== (q - 1) * (q - 2) / 2 || equal5 % 3 || equal7 % 3) {
    throw new Error('Enumeration identity failed at degree ' + m);
  }
  // Two equal-syndrome, different pairs are disjoint, since the checks have coprime exponents.
  // Each four-symbol word gives exactly three partitions into two unordered pairs.
  return {m, modulus, unorderedPairs: pairs, A4_3_5: equal5 / 3, A4_3_7: equal7 / 3};
}

const highestDegree = Number(process.argv[2] || 15);
if (!Number.isInteger(highestDegree) || highestDegree < 1 || highestDegree > 15) {
  throw new Error('Degree must be an integer from 1 to 15.');
}
for (let m = 1; m <= highestDegree; m++) {
  console.log(JSON.stringify(weights(m)));
}
