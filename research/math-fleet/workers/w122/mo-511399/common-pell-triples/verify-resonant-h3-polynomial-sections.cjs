// Exact coefficient checks for ResonantH3PolynomialSections.md. Run using Node.js.
'use strict';

const checks = [];
function trim(a) {
  while (a.length > 1 && a[a.length - 1] === 0n) a.pop();
  return a;
}
function add(a, b) {
  return trim(Array.from({length: Math.max(a.length, b.length)}, (_, i) => (a[i] || 0n) + (b[i] || 0n)));
}
function scale(a, n) { return trim(a.map(x => x * BigInt(n))); }
function mul(a, b) {
  const c = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) c[i + j] += a[i] * b[j];
  return trim(c);
}
const sq = a => mul(a, a);
const linear = n => [BigInt(n), 1n];
const c = n => [BigInt(n)];
function eq(label, a, b) {
  if (a.toString() !== b.toString()) throw new Error(label + ': ' + a + ' != ' + b);
  checks.push(label);
}
function truth(label, value) {
  if (!value) throw new Error(label);
  checks.push(label);
}
const t = linear(0);
const A = linear(16), E = linear(12);
const C = mul(linear(15), [48n, 15n, 1n]);
const U = mul(mul(linear(6), linear(8)), linear(14));
const W = mul(linear(2), linear(12));
eq('geometric mean', sq(W), add(mul(t, U), c(576)));
eq('third coefficient from adjacent sections', C, add(add(t, U), scale(W, 2)));
eq('A minus E', add(scale(A, 9), scale(E, -16)), [-48n, -7n]);
eq('C minus A', add(C, scale(A, -9)), mul(linear(12), [48n, 18n, 1n]));
eq('C minus E', add(C, scale(E, -16)), mul(mul(linear(16), linear(3)), linear(11)));

eq('adjacent V first factor', add(mul(A, t), c(64)), sq(linear(8)));
eq('adjacent V second factor', add(mul(E, t), c(36)), sq(linear(6)));
eq('adjacent V last factor', add(mul(C, t), c(576)), sq([24n, 15n, 1n]));
eq('adjacent U first factor', add(mul(A, U), c(64)), sq([104n, 22n, 1n]));
eq('adjacent U second factor', add(mul(E, U), c(36)), sq([90n, 20n, 1n]));
eq('adjacent U last factor', add(mul(C, U), c(576)), sq(add(U, W)));
const f = add(mul(A, linear(2)), c(16)), g = add(mul(E, linear(2)), c(9));
eq('regular fourth section', add(mul(C, linear(2)), c(144)), mul(f, g));
eq('fixed height first factor', add(scale(A, 9), c(64)), [208n, 9n]);
eq('fixed height second/third product square', mul(add(scale(E, 9), c(36)), add(scale(C, 9), c(576))),
  scale(sq(mul(linear(16), linear(7))), 81));

const nt = [-208n, 0n, 64n]; // 9t
eq('linear common root after T substitution', add(scale(nt, 7), c(432)), scale([-16n, 0n, 7n], 64));
eq('A meets C rational root pair', add(nt, c(108)), scale([-25n, 0n, 16n], 4));
eq('E meets C rational root pair', add(nt, c(144)), scale([-1n, 0n, 1n], 64));
eq('second E/C quadratic', add(nt, c(27)), [-181n, 0n, 64n]);
eq('third E/C quadratic', add(nt, c(99)), [-109n, 0n, 64n]);
eq('possible quartic factor', add(add(sq(nt), scale(nt, 162)), c(48 * 81)),
  add(sq([-127n, 0n, 64n]), c(-2673)));
truth('quartic norm and quadratic-field nonsquares', 127 ** 2 - 81 * 33 === 116 ** 2
  && 127 + 116 === 243 && 127 - 116 === 11 && 243 % 2 === 1 && 11 % 2 === 1);
truth('different quadratic odd-coefficient ratios', 36 * 25 !== 324);
for (const [a, b, w, numer, den] of [[16, 3, 7, -1, 1], [16, 11, 15, -1, 9], [3, 11, 2, 1, 4]]) {
  eq('g root pair at minus ' + a + ', ' + b,
    add(scale(mul(E, linear(w)), den), c(36 * numer)), scale(mul(linear(a), linear(b)), den));
}
eq('repeated f in exceptional candidate', add(mul(A, [672n, 49n]), c(64)), sq([104n, 7n]));
eq('repeated g in exceptional candidate', add(mul(E, [672n, 49n]), c(36)), sq([90n, 7n]));
truth('exceptional nonsquare at t=1', 9 + 16 * 721 === 11545 && 107 ** 2 < 11545 && 11545 < 108 ** 2);
eq('shared root remaining f factorization', add(mul(A, [20n, 7n]), c(256)), mul(linear(12), [48n, 7n]));
truth('leading square scale', 64 * 36 * 576 === 1152 ** 2);
const output = {variable: 't=(64*T^2-208)/9', exactChecks: checks.length, passed: checks,
  quadraticAbscissas: ['t', '4*(t+2)'],
  markedRationalSpanPolynomialAbscissas: ['0', '9', 't', '4*(t+2)', '(t+6)*(t+8)*(t+14)']};
console.log(JSON.stringify(output, null, 2));
