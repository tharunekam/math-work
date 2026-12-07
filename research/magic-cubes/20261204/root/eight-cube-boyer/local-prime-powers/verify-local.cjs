"use strict";

// All points use Y^2 = X^3 - 432 D^2. null represents the identity.
// A rational number is a reduced [numerator, positive denominator] pair.
const D = 1147627n;
const A = 240597n;
const K = -432n * D ** 2n;

function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

function fraction(a, b = 1n) {
  if (!b) throw Error("zero denominator");
  if (b < 0n) [a, b] = [-a, -b];
  const d = gcd(a, b);
  return [a / d, b / d];
}

const plus = (a, b) => fraction(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
const minus = (a, b) => fraction(a[0] * b[1] - b[0] * a[1], a[1] * b[1]);
const mul = (a, b) => fraction(a[0] * b[0], a[1] * b[1]);
const div = (a, b) => fraction(a[0] * b[1], a[1] * b[0]);
const inversePoint = p => p ? [p[0], [-p[1][0], p[1][1]]] : null;

function addPoints(p, q) {
  if (!p || !q) return p || q;
  const difference = minus(p[0], q[0]);
  let slope;
  if (difference[0]) {
    slope = div(minus(p[1], q[1]), difference);
  } else {
    if (!plus(p[1], q[1])[0]) return null;
    slope = div(mul(fraction(3n), mul(p[0], p[0])), mul(fraction(2n), p[1]));
  }
  const x = minus(minus(mul(slope, slope), p[0]), q[0]);
  return [x, minus(mul(slope, minus(p[0], x)), p[1])];
}

function multiple(n, p) {
  if (n < 0) return multiple(-n, inversePoint(p));
  let total = null;
  while (n) {
    if (n % 2) total = addPoints(total, p);
    n = Math.floor(n / 2);
    if (n) p = addPoints(p, p);
  }
  return total;
}

const basis = [
  [fraction(320268n), fraction(179670348n)],
  [fraction(1059348n), fraction(1090069092n)],
  [fraction(13771524n), fraction(51106125564n)],
  [fraction(2703801n, 25n), fraction(3297904299n, 125n)]
];
const lower = p => p && div(minus(p[1], fraction(36n * D)), mul(fraction(6n), p[0]));
const upper = p => p && div(plus(p[1], fraction(36n * D)), mul(fraction(6n), p[0]));

function integerValuation(a, p) {
  if (!a) return Infinity;
  let n = 0;
  while (a % p === 0n) { a /= p; n++; }
  return n;
}

function valuation(q, p) {
  return integerValuation(q[0], p) - integerValuation(q[1], p);
}

const mod = (a, m) => ((a % m) + m) % m;
function residue(q, prime, modulus) {
  if (!q || valuation(q, prime) < 0) return null;
  const m = BigInt(modulus);
  let [a, b] = [mod(Number(q[1] % m), modulus), modulus];
  let [s, t] = [1, 0];
  while (b) {
    const quotient = Math.floor(a / b);
    [a, b] = [b, a - quotient * b];
    [s, t] = [t, s - quotient * t];
  }
  if (a !== 1) throw Error("nonunit denominator");
  return mod(Number(q[0] % m) * s, modulus);
}

function depth(p, prime) {
  if (!p) return Infinity;
  const x = prime === 2n ? div(p[0], fraction(4n)) : p[0];
  return Math.max(0, -valuation(x, prime) / 2);
}

function cubeTable(m) {
  return Array.from({length: m}, (_, k) => Number(BigInt(k) ** 3n % BigInt(m)));
}

function assert(condition, message) {
  if (!condition) throw Error(message);
}

function primaryThree(i, j) {
  return (j === 2 && [2, 5, 8].includes(i)) || (j === 0 && [4, 7].includes(i));
}

function coefficientTests([a, b, c, d]) {
  const I = b + 5 * c + d, J = a + 2 * c;
  const i = mod(I, 9), j = mod(J, 3);
  const first = primaryThree(i, j);
  const second = i === 1 && j === 0 && ![0, 1, 8].includes(mod((I - 1) / 9 + 8 * (J / 3) + 7 * c + 7 * d, 9));
  const dyadic = [10, 22, 34].includes(mod(20 * a + b + 5 * c + 15 * d, 48));
  return {first, second, dyadic};
}

function checkThree() {
  const [p, r, s, u] = basis;
  const kernel = [
    multiple(3, p), multiple(9, r),
    addPoints(s, inversePoint(addPoints(multiple(5, r), multiple(2, p)))),
    addPoints(u, inversePoint(r))
  ];
  const formalDepths = kernel.map(q => depth(q, 3n));
  const tMod81 = kernel.map(q => residue(div([-q[0][0], q[0][1]], q[1]), 3n, 81));
  assert(formalDepths.join() === "2,2,2,2" && tMod81.join() === "9,72,18,18", "3-adic kernel");
  const representatives = [], cosets = [], rejected = [];
  for (let i = 0; i < 9; i++) for (let j = 0; j < 3; j++) {
    const point = addPoints(multiple(i, r), multiple(j, p));
    assert(representatives.every(old => depth(addPoints(point, inversePoint(old)), 3n) < 2), "duplicate primary coset");
    representatives.push(point);
    const b = lower(point), b27 = residue(b, 3n, 27);
    cosets.push({i, j, b_mod_27: b27, b_valuation: b ? valuation(b, 3n) : null});
    const fails = b27 !== null && b27 % 3 === 0 && ![0, 3, 9, 18].includes(b27);
    assert(fails === primaryThree(i, j), "primary cube classes");
    if (fails) rejected.push([i, j]);
  }
  const secondary = [];
  for (let k = 0; k < 9; k++) {
    const coefficient = 1 + 9 * (k <= 4 ? k : k - 9);
    const b243 = residue(lower(multiple(coefficient, r)), 3n, 243);
    assert(b243 === (165 + 27 * k) % 243, "secondary cube classes");
    secondary.push({k, coefficient, b_mod_243: b243});
  }
  const roots = new Set();
  for (let a = 0; a < 243; a++) if (a ** 3 % 243 === 8911 % 243) roots.add(a % 81);
  assert([...roots].join() === "55", "wrong 3-adic root");
  const cubes = cubeTable(6561), residues = new Set(cubes), allowed = [];
  for (let b = 0; b < 243; b += 3) {
    const pass = residues.has(mod(cubes[b] - Number(A), 6561));
    const computed = [0, 9, 18].includes(b % 27) ||
      (b % 27 === 3 && [0, 1, 8].includes(mod((b - 165) / 27, 9)));
    assert(pass === computed, "divisible affine b modulo 243");
    if (pass) allowed.push(b);
  }
  return {
    formal_depths: formalDepths, kernel_t_mod_81: tMod81, primary_cosets: cosets,
    rejected_primary: rejected, secondary, alpha_mod_81: [...roots],
    divisible_b_mod_243_passing_mod_6561: allowed,
    excluded_fraction_through_two_tests: "17/81", excluded_3_adic_density: "25/117"
  };
}

function checkTwo() {
  const r = basis[1], coeff = [20, 1, 5, 15];
  const depths = basis.map((p, i) => depth(addPoints(p, inversePoint(multiple(coeff[i], r))), 2n));
  assert(depths.every(h => h >= 5), "dyadic basis images");
  assert([3, 24, 48].map(n => depth(multiple(n, r), 2n)).join() === "1,4,5", "dyadic period");
  const representatives = [];
  for (let i = 0; i < 48; i++) {
    const c32 = residue(upper(multiple(i <= 24 ? i : i - 48, r)), 2n, 32);
    if (c32 !== null && c32 % 8 === 4) representatives.push([i, c32]);
  }
  assert(JSON.stringify(representatives) === "[[10,4],[22,28],[34,20],[46,12]]", "dyadic disk");
  return {
    basis_residue_mod_48: coeff,
    formal_difference_depths: depths.map(d => d === Infinity ? "identity" : d),
    upper_root_representatives: representatives, dyadic_excluded_through_mod_512: "1/16",
    dyadic_excluded_2adic_density: "1/14",
    combined_finite_exclusion: "7/27", combined_full_local_exclusion: "17/63"
  };
}

function independentBox() {
  const three = {bound: 2, vectors: 0, excluded_first: 0, excluded_second: 0, passed: 0};
  const both = {vectors: 0, rejected_at_2: 0, rejected_at_3: 0, rejected_either: 0, pass_both: 0};
  const cb2 = cubeTable(512), cb3 = cubeTable(6561), set2 = new Set(cb2), set3 = new Set(cb3);
  const coefficients = [-2, -1, 0, 1, 2];
  const points = basis.map(p => coefficients.map(n => multiple(n, p)));
  for (const a of coefficients) for (const b of coefficients)
  for (const c of coefficients) for (const d of coefficients) {
    const point = addPoints(addPoints(points[0][a+2], points[1][b+2]), addPoints(points[2][c+2], points[3][d+2]));
    const low = residue(lower(point), 3n, 6561), high = residue(upper(point), 2n, 512);
    const pass2 = high === null || set2.has(mod(cb2[high] - Number(A + D), 512));
    const pass3 = low === null || set3.has(mod(cb3[low] - Number(A), 6561));
    const {first, second, dyadic} = coefficientTests([a, b, c, d]);
    assert(pass2 === !dyadic && pass3 === !(first || second), "coefficient-box mismatch");
    three.vectors++;
    if (first) three.excluded_first++;
    else if (second) three.excluded_second++;
    else three.passed++;
    both.vectors++;
    if (!pass2) both.rejected_at_2++;
    if (!pass3) both.rejected_at_3++;
    if (!pass2 || !pass3) both.rejected_either++;
    else both.pass_both++;
  }
  return {three, both};
}

for (const [x, y] of basis) {
  assert(minus(mul(y, y), plus(mul(x, mul(x, x)), fraction(K)))[0] === 0n, "basis off curve");
}
const at3 = checkThree(), at2 = checkTwo(), box = independentBox();
const {dyadic_excluded_through_mod_512, dyadic_excluded_2adic_density, combined_finite_exclusion, combined_full_local_exclusion, ...certificate} = at2;
console.log(JSON.stringify({
  at_3: {coefficient_box_control: box.three, ...at3},
  at_2: {...certificate, control: box.both, dyadic_excluded_through_mod_512,
         dyadic_excluded_2adic_density, combined_finite_exclusion, combined_full_local_exclusion}
}, null, 2));
