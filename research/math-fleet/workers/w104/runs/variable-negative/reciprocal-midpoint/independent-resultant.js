'use strict';

const fs = require('fs');
const path = require('path');
const input = process.argv[2] || path.join(__dirname, 'resultant.json');
const candidate = JSON.parse(fs.readFileSync(input, 'utf8'));

// Tables for GF(256), with modulus X^8 + X^4 + X^3 + X^2 + 1.
const exp = new Uint16Array(510);
const log = new Uint16Array(256);
let generatorPower = 1;
const nonzero = new Set();
for (let i = 0; i < 255; i++) {
  nonzero.add(generatorPower);
  exp[i] = exp[255 + i] = generatorPower;
  log[generatorPower] = i;
  generatorPower *= 2;
  if (generatorPower >= 256) generatorPower ^= 0x11d;
}
if (nonzero.size !== 255 || generatorPower !== 1) throw Error('Invalid primitive modulus');
const mul = (a, b) => a && b ? exp[log[a] + log[b]] : 0;
const square = a => mul(a, a);

// In the variable C let v=(C+1)^2 and w=(c+1)^4. Eliminating b and B from
// the four Artin-Schreier equations gives the polynomials with coefficients below:
// F = c²v⁴A² + c²C²w² + v² + c²C²v²A + cC²v²
// G = (C²D+C)w² + v²(c⁴A+c³+c²C²).
function sylvesterDeterminant(c, A, D) {
  const c2 = square(c), c3 = mul(c2, c), c4 = square(c2), w2 = square(c4 ^ 1);
  const U = mul(c2, square(A)), V = mul(c2, A) ^ c, T = mul(c4, A) ^ c3;
  const F = new Uint16Array(9);
  const G = new Uint16Array(7);
  F[8] = U;
  F[6] = V;
  F[4] = 1;
  F[2] = V ^ mul(c2, w2);
  F[0] = U ^ 1;
  G[6] = c2;
  G[4] = G[0] = T;
  G[2] = mul(w2, D) ^ c2;
  G[1] = w2;
  const n = 14;
  const matrix = new Uint16Array(n * n);
  for (let i = 0; i < 6; i++) matrix.set(F, n * i + i);
  for (let i = 0; i < 8; i++) matrix.set(G, n * (i + 6) + i);
  let det = 1;
  for (let col = 0; col < n; col++) {
    let pivot = col;
    while (pivot < n && matrix[n * pivot + col] === 0) pivot++;
    if (pivot === n) return 0;
    if (pivot !== col) {
      for (let j = col; j < n; j++) {
        const a = n * col + j, b = n * pivot + j;
        [matrix[a], matrix[b]] = [matrix[b], matrix[a]];
      }
    }
    const diagonal = matrix[n * col + col];
    det = mul(det, diagonal);
    const inverse = exp[255 - log[diagonal]];
    for (let i = col + 1; i < n; i++) {
      if (matrix[n * i + col] === 0) continue;
      const factor = mul(matrix[n * i + col], inverse);
      for (let j = col + 1; j < n; j++) {
        matrix[n * i + j] ^= mul(factor, matrix[n * col + j]);
      }
    }
  }
  return det;
}

function powers(x, d) {
  const a = [1];
  for (let i = 1; i <= d; i++) a.push(mul(x, a[i - 1]));
  return a;
}

function verify() {
  if (new Set(candidate.map(x => x.join(','))).size !== candidate.length) {
    throw Error('Duplicate candidate monomial');
  }
  for (const [i, a, d] of candidate) {
    if (i > 124 || a > 20 || d > 8) throw Error('Candidate exceeds interpolation degree');
  }
  // Each determinant term chooses six F entries and eight G entries. Its
  // separate (c,A,D) degrees are at most (6·10+8·8, 6·2+8, 8).
  let checks = 0;
  for (let c = 0; c < 125; c++) {
    const cp = powers(c, 124);
    for (let A = 0; A < 21; A++) {
      const ap = powers(A, 20);
      const rows = new Uint16Array(9);
      for (const [i, a, d] of candidate) rows[d] ^= mul(cp[i], ap[a]);
      for (let D = 0; D < 9; D++) {
        let value = 0;
        for (let j = 8; j >= 0; j--) value = mul(value, D) ^ rows[j];
        if (value !== sylvesterDeterminant(c, A, D)) {
          throw Error(JSON.stringify({c, A, D, value}));
        }
        checks++;
      }
    }
  }

  // Perform exact long division over GF(2)[c] at each A,D coefficient.
  const rows = new Map();
  for (const [i, a, d] of candidate) {
    const key = a + 32 * d;
    rows.set(key, (rows.get(key) || 0n) ^ (1n << BigInt(i)));
  }
  const divisor = (1n << 40n) | (1n << 8n);
  const degree = x => x === 0n ? -1 : x.toString(2).length - 1;
  let maxDegree = -1, reducedMonomials = 0;
  for (const row of rows.values()) {
    let p = row, quotient = 0n;
    while (degree(p) >= 40) {
      const shift = BigInt(degree(p) - 40);
      p ^= divisor << shift;
      quotient ^= 1n << shift;
    }
    if (p !== 0n) throw Error('Nonzero remainder');
    maxDegree = Math.max(degree(quotient), maxDegree);
    reducedMonomials += quotient.toString(2).replaceAll('0', '').length;
  }
  if (maxDegree !== 36) throw Error('Wrong residual degree');
  return {coefficient_field: 'GF(256)', modulus: '0x11d', grid: [125,21,9],
    separate_degrees: [124,20,8], exact_grid_checks: checks,
    determinant_monomials: candidate.length, divisor: 'c^8(c+1)^32',
    residual_monomials: reducedMonomials, residual_c_degree: maxDegree};
}
console.log(JSON.stringify(verify(), null, 2));
