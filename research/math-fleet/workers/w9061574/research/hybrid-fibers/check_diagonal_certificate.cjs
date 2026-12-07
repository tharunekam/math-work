"use strict";

const fs = require("node:fs");

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function modPow(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent % 2n === 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent /= 2n;
  }
  return result;
}

function gcd(a, b) {
  while (b > 0n) [a, b] = [b, a % b];
  return a;
}

function verify(certificate) {
  const period = certificate.period;
  assert(Number.isSafeInteger(period) && period > 0, "invalid global period");
  const c = BigInt(certificate.coefficient);
  const modulus = BigInt(certificate.modulus);
  const priorModulus = BigInt(certificate.priorModulus);
  const root = BigInt(certificate.root);
  const residue = BigInt(certificate.residue);
  assert(c > 0n && modulus > 1n && priorModulus > 1n, "invalid CRT or coefficient");
  assert(root > 0n && root < modulus && gcd(root, 6n) === 1n, "invalid positive root");
  assert(root % priorModulus === BigInt(certificate.priorRoot), "earlier root progression");
  assert(residue % priorModulus === BigInt(certificate.priorResidue), "earlier multiplier progression");
  assert(modPow(root, 7n, modulus) === residue, "global seventh power");

  const counts = new Uint32Array(period);
  let product = priorModulus;
  let maxDivisor = 0n;

  function checkClass(r, n, divisor) {
    assert(Number.isSafeInteger(r) && Number.isSafeInteger(n), "nonintegral class");
    assert(0 <= r && r < n && period % n === 0, "invalid local period");
    assert(divisor > 1n && modulus % divisor === 0n && gcd(divisor, 6n) === 1n, "invalid divisor");
    assert(modPow(6n, BigInt(n), divisor) === 1n, "incorrect power period");
    const value = c * modPow(root, 7n, divisor) * modPow(6n, BigInt(r), divisor) + 1n;
    assert(value % divisor === 0n, "failed divisor congruence");
    if (divisor > maxDivisor) maxDivisor = divisor;
    for (let t = r; t < period; t += n) counts[t]++;
  }

  for (const [r, n, decimalDivisor] of certificate.alreadyFixed) {
    const divisor = BigInt(decimalDivisor);
    assert(priorModulus % divisor === 0n, "divisor from earlier progression");
    checkClass(r, n, divisor);
  }
  for (const [r, n, decimalDivisor, decimalRoot] of certificate.newClasses) {
    const divisor = BigInt(decimalDivisor);
    const localRoot = BigInt(decimalRoot);
    assert(gcd(product, divisor) === 1n, "duplicate or noncoprime modulus");
    assert(root % divisor === localRoot, "local root");
    checkClass(r, n, divisor);
    product *= divisor;
  }
  assert(product === modulus, "new CRT modulus does not equal product");
  assert(root ** 7n > maxDivisor, "strict properness");
  const histogram = {};
  for (const multiplicity of counts) {
    histogram[multiplicity] = (histogram[multiplicity] || 0) + 1;
  }
  assert(histogram[0] === undefined, "uncovered residue class");
  return {
    coefficient: certificate.coefficient,
    period,
    alreadyFixed: certificate.alreadyFixed.length,
    newModuli: certificate.newClasses.length,
    modulusDigits: String(modulus).length,
    rootDigits: String(root).length,
    maxDivisorDigits: String(maxDivisor).length,
    histogram,
  };
}

assert(process.argv.length === 3, "usage: node check_diagonal_certificate.cjs certificate.json");
const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
console.log(JSON.stringify(verify(input), null, 2));
