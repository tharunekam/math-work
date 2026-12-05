'use strict';
function add(...polynomials) {
  const n = Math.max(...polynomials.map(p => p.length));
  const result = Array(n).fill(0n);
  for (const p of polynomials) for (let i = 0; i < p.length; i++) result[i] += p[i];
  while (result.length > 1 && result.at(-1) === 0n) result.pop();
  return result;
}
function scale(coefficient, p) {
  return p.map(value => BigInt(coefficient) * value);
}
function multiply(a, b) {
  const result = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) result[i+j] += a[i] * b[j];
  return result;
}
function equal(a, b) {
  const difference = add(a, scale(-1, b));
  if (difference.some(value => value !== 0n)) throw Error('polynomial identity failed');
}
const k = [0n, 1n], km1 = [-1n, 1n], km2 = [-2n, 1n];
const square = multiply(k, k);
const falling3 = multiply(multiply(k, km1), km2);
const squareTimesPrevious = multiply(square, km1);
const kTimesPrevious = multiply(k, km1);
const rows = [
  { LF: scale(4, falling3), BF: [0n] },
  { LF: scale(-8, squareTimesPrevious), BF: [0n] },
  { LF: [0n], BF: scale(14, kTimesPrevious) },
  { LF: scale(-2, squareTimesPrevious), BF: [0n] },
  { LF: [0n], BF: scale(6, kTimesPrevious) },
  { LF: scale(-8, falling3), BF: [0n] },
  { LF: [0n], BF: scale(9, multiply(km1, km2)) }
];
const LF = add(...rows.map(row => row.LF));
const BF = add(...rows.map(row => row.BF));
equal(LF, scale(-2, multiply(multiply(k, km1), [-4n, 7n])));
equal(BF, multiply(km1, [-18n, 29n]));
const afterQuartic = add(scale(5, LF), scale(2, multiply(k, BF)));
equal(afterQuartic, scale(-4, multiply(multiply(k, km1), [-1n, 3n])));
const evaluate = (p, value) => p.reduceRight((sum, coefficient) => sum * value + coefficient, 0n);
if (evaluate(LF, 2n) !== -40n || evaluate(BF, 2n) !== 40n) throw Error('quadratic specialization');
const receipt = {
  status: 'passed',
  common_denominator: 360,
  LF_coefficients: LF.map(String),
  BF_coefficients: BF.map(String),
  after_quartic_denominator: 1800,
  after_quartic_coefficients: afterQuartic.map(String),
  statement: 'lower seven terms = -k*(k-1)*(3*k-1)/450 times LF after the quartic relation'
};
if (typeof module !== 'undefined') module.exports = receipt;
if (typeof console !== 'undefined') console.log(JSON.stringify(receipt));
