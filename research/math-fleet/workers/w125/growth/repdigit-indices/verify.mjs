// Run with Node 18 or newer. All mathematical arithmetic uses BigInt.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const certificate = JSON.parse(readFileSync(new URL("certificate.json", import.meta.url), "utf8"));
const Q = 10n ** 9n;
assert.equal(BigInt(certificate.radix), Q);

function digitsDifference(value) {
  const digits = String(value);
  let result = 0n;
  for (let i = 1; i < digits.length; i++) {
    const gap = Math.abs(Number(digits[i]) - Number(digits[i - 1]));
    result = 10n * result + BigInt(gap);
  }
  return result;
}

function triangularInput(digit, length) {
  const index = BigInt(String(digit).repeat(length));
  return index * (index + 1n) / 2n;
}

function mod(value, prime) {
  return (value % prime + prime) % prime;
}

function power(base, exponent, prime) {
  let answer = 1n;
  for (base = mod(base, prime); exponent > 0n; exponent /= 2n) {
    if (exponent % 2n === 1n) answer = answer * base % prime;
    base = base * base % prime;
  }
  return answer;
}

const testedPrimes = new Set();
function primeOf(number) {
  assert(Number.isSafeInteger(number) && number >= 3 && number % 2 === 1);
  if (!testedPrimes.has(number)) {
    for (let i = 3; i * i <= number; i += 2) assert.notEqual(number % i, 0);
    testedPrimes.add(number);
  }
  return BigInt(number);
}

// Test the square class of h*[8*(a*x^2+b*x+c)+h].
// This equals h^2*(8*D+1), so clearing the denominator preserves square classes.
function residueTester(row, p) {
  const [a, b, c, h] = row.polynomial.map(BigInt);
  assert.notEqual(h % p, 0n);
  const coeff = [8n * a * h, 8n * b * h, (8n * c + h) * h].map(x => mod(x, p));
  const quadraticResidues = new Set();
  for (let z = 0n; z <= p / 2n; z++) quadraticResidues.add(z * z % p);
  return x => quadraticResidues.has(((coeff[0] * x + coeff[1]) * x + coeff[2]) % p);
}

function verifyWords(row) {
  const [u, v, w, y, z] = row.words;
  assert.equal(v.length, 9);
  assert.equal(y.length, 9);
  assert.match(u + v + w + y + z, /^[1-9][0-9]*$/);
  assert.match(u + w + z, /^[1-9][0-9]*$/);
  const [a, b, c, h] = row.polynomial.map(BigInt);
  assert(h > 0n);
  for (let e = 0; e <= 3; e++) {
    const actual = triangularInput(row.digit, row.seed + 9 * e);
    assert.equal(u + v.repeat(e) + w + y.repeat(e) + z, String(actual));
    const x = Q ** BigInt(e);
    assert.equal(h * digitsDifference(actual), a * x * x + b * x + c);
  }
}

const special = row => (row.digit === 1 && row.seed === 11) || (row.digit === 8 && row.seed === 10);
function verifyBase(row) {
  const L = row.period;
  assert(Number.isSafeInteger(L) && L > 0 && L <= 27720);
  const admissible = Array(L).fill(true);
  for (const number of row.primes) {
    const p = primeOf(number);
    assert.equal(power(Q, BigInt(L), p), 1n);
    const test = residueTester(row, p);
    let x = 1n;
    for (let e = 0; e < L; e++) {
      if (admissible[e] && !test(x)) admissible[e] = false;
      x = x * Q % p;
    }
  }
  const remaining = admissible.flatMap((yes, i) => yes ? [i] : []);
  assert.deepEqual(remaining, special(row) ? [27719] : []);
  assert.deepEqual(remaining, row.survivors);
  if (special(row)) assert.equal(L, 27720);
}

function verifyLift(row, M, ell, witnesses) {
  const admissible = Array(ell).fill(true);
  for (const number of witnesses) {
    const p = primeOf(number);
    const stride = power(Q, M, p);
    assert.equal(power(stride, BigInt(ell), p), 1n);
    const test = residueTester(row, p);
    let x = power(Q, p - 2n, p);
    assert.equal(x * Q % p, 1n);
    for (let j = 0; j < ell; j++) {
      if (admissible[j] && !test(x)) admissible[j] = false;
      x = x * stride % p;
    }
  }
  assert.deepEqual(admissible.flatMap((yes, j) => yes ? [j] : []), [0]);
}

function verifyHeightParameters(row) {
  const [a, b, c, h] = row.polynomial.map(BigInt);
  const A = 8n * a, B = 8n * b, C = 8n * c + h;
  const H = A * h, delta = B * B - 4n * A * C;
  assert(0n < A && A < 10n ** 29n && -(10n ** 20n) < B && B < 0n);
  assert.equal(C, -1388417507n);
  assert.equal(h, 333333333n);
  assert(H < 10n ** 37n && H % 27n === 0n && H % 81n !== 0n);
  assert(0n < delta && delta < 10n ** 40n);
  assert(2n * A + B > A);
}

const rowIndex = new Map();
for (const row of certificate.rows) {
  assert([1, 8].includes(row.digit) && Number.isInteger(row.seed) && row.seed >= 3 && row.seed <= 11);
  const id = row.digit + "/" + row.seed;
  assert(!rowIndex.has(id));
  rowIndex.set(id, row);
  verifyWords(row);
  verifyBase(row);
  if (special(row)) verifyHeightParameters(row);
}
assert.equal(rowIndex.size, 18);

let M = 27720n;
for (const lift of certificate.lifts) {
  const ell = lift.factor;
  assert(Number.isSafeInteger(ell) && ell >= 2 && ell <= 1000);
  verifyLift(rowIndex.get("1/11"), M, ell, lift.one);
  verifyLift(rowIndex.get("8/10"), M, ell, lift.eight);
  M *= BigInt(ell);
}
assert.equal(M, BigInt(certificate.final_multiple));
assert(M > 10n ** 144n);

const hits = [];
for (let digit = 1; digit <= 9; digit++) {
  for (let k = 1; k <= 2; k++) {
    const output = digitsDifference(triangularInput(digit, k));
    for (let j = 0n; j * (j + 1n) / 2n <= output; j++)
      if (j * (j + 1n) / 2n === output) hits.push([digit, k]);
  }
}
assert.deepEqual(hits, [[1,1],[1,2],[2,1],[3,1],[3,2],[4,1],[6,1],[6,2],[7,1],[8,1],[9,1]]);
console.log("PASS: 18 word and polynomial identities, 18 initial covers, " + certificate.lifts.length +
  " simultaneous lifts, a " + String(M).length + "-digit final divisor, and 11 small hits.");
