// Run with Node.js. Every coefficient and determinant uses exact BigInt arithmetic.
// Rows are vector components times sorted degree-four input monomials.
// Columns are (derivative coordinate, sorted cubic-coordinate triple).
"use strict";

function triples(n) {
  const result = [];
  for (let i = 0; i < n; i++)
    for (let j = i; j < n; j++)
      for (let k = j; k < n; k++) result.push([i, j, k]);
  return result;
}

const cubicTriples = triples(3);
const basis = [];
for (let derivative = 0; derivative < 3; derivative++)
  for (const triple of cubicTriples) basis.push([derivative, ...triple]);

function sameTriple(i, j, k, target) {
  return [i, j, k].sort((a, b) => a - b).join(",") === target.join(",");
}

// C_002 = 1 and C_112 = t. Each entry is [constant coefficient, t coefficient].
function cubicEntry(i, j, k) {
  const key = [i, j, k].sort((a, b) => a - b).join(",");
  if (key === "0,0,2") return [1n, 0n];
  if (key === "1,1,2") return [0n, 1n];
  return [0n, 0n];
}

function buildMatrix() {
  const rows = new Map();
  function add(output, inputs, column, multiple, entry) {
    if (entry[0] === 0n && entry[1] === 0n) return;
    // Match the four input-variable labels 1,2,3 in the independently built matrix.
    const key = [output, ...inputs.map(i => i + 1).sort((a, b) => a - b)].join(",");
    if (!rows.has(key)) rows.set(key, basis.map(() => [0n, 0n]));
    const cell = rows.get(key)[column];
    cell[0] += multiple * entry[0];
    cell[1] += multiple * entry[1];
  }

  for (let column = 0; column < basis.length; column++) {
    const [w, ...target] = basis[column];
    for (let output = 0; output < 3; output++)
      for (let a = 0; a < 3; a++)
        for (let b = 0; b < 3; b++)
          for (let c = 0; c < 3; c++)
            for (let d = 0; d < 3; d++) {
              if (sameTriple(b, c, d, target))
                add(output, [a, w, c, d], column, 2n, cubicEntry(output, a, b));
              if (sameTriple(output, c, d, target))
                add(output, [a, b, c, d], column, 5n, cubicEntry(w, a, b));
              if (sameTriple(output, a, b, target))
                add(output, [w, a, c, d], column, -4n, cubicEntry(b, c, d));
            }
  }
  // Coefficients in the first expression sum over b, whereas its J indicator
  // includes b. The second expression has no b in its J indicator; here b belongs
  // to C(w,a,b). All four nested sums are required.
  const keys = [...rows.keys()].filter(key => rows.get(key).some(cell => cell.some(Boolean))).sort();
  return { keys, matrix: keys.map(key => rows.get(key)) };
}

function determinant(matrix) {
  const a = matrix.map(row => row.map(BigInt));
  let previous = 1n;
  let sign = 1n;
  for (let column = 0; column < a.length - 1; column++) {
    let pivotRow = column;
    while (pivotRow < a.length && a[pivotRow][column] === 0n) pivotRow++;
    if (pivotRow === a.length) return 0n;
    if (pivotRow !== column) {
      [a[pivotRow], a[column]] = [a[column], a[pivotRow]];
      sign = -sign;
    }
    const pivot = a[column][column];
    for (let row = column + 1; row < a.length; row++)
      for (let j = column + 1; j < a.length; j++) {
        const numerator = pivot * a[row][j] - a[row][column] * a[column][j];
        if (numerator % previous !== 0n) throw Error("nonexact Bareiss division");
        a[row][j] = numerator / previous;
      }
    for (let row = column + 1; row < a.length; row++) a[row][column] = 0n;
    previous = pivot;
  }
  return sign * a.at(-1).at(-1);
}

function trim(polynomial) {
  while (polynomial.length > 1 && polynomial.at(-1) === 0n) polynomial.pop();
  return polynomial;
}
function integerGcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function addPolynomials(a, b) {
  return trim(Array.from({ length: Math.max(a.length, b.length) },
    (_, i) => (a[i] || 0n) + (b[i] || 0n)));
}
function scalePolynomial(a, scale) {
  return trim(a.map(coefficient => coefficient * scale));
}
function multiplyPolynomials(a, b) {
  const result = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++)
    for (let j = 0; j < b.length; j++) result[i + j] += a[i] * b[j];
  return trim(result);
}
function evaluate(polynomial, x) {
  return polynomial.reduceRight((value, coefficient) => value * x + coefficient, 0n);
}
function primitive(polynomial) {
  let divisor = polynomial.reduce(integerGcd, 0n);
  if (divisor === 0n) return [0n];
  if (polynomial.at(-1) < 0n) divisor = -divisor;
  return trim(polynomial.map(coefficient => coefficient / divisor));
}
function interpolate(values) {
  const degreeBound = values.length - 1;
  const factorial = [1n];
  for (let i = 1; i <= degreeBound; i++) factorial.push(factorial.at(-1) * BigInt(i));
  const denominator = factorial[degreeBound];
  let differences = values.slice();
  let falling = [1n];
  let numerator = [0n];
  for (let degree = 0; degree <= degreeBound; degree++) {
    numerator = addPolynomials(numerator,
      scalePolynomial(falling, differences[0] * (denominator / factorial[degree])));
    differences = differences.slice(1).map((value, i) => value - differences[i]);
    falling = multiplyPolynomials(falling, [-BigInt(degree), 1n]);
  }
  if (numerator.some(coefficient => coefficient % denominator !== 0n))
    throw Error("nonintegral interpolated coefficient");
  return trim(numerator.map(coefficient => coefficient / denominator));
}
function remainder(a, b) {
  a = a.slice();
  while (a.length >= b.length && a.some(Boolean)) {
    const shift = a.length - b.length;
    const leading = a.at(-1);
    a = scalePolynomial(a, b.at(-1));
    const subtraction = Array(shift).fill(0n).concat(scalePolynomial(b, -leading));
    a = primitive(addPolynomials(a, subtraction));
  }
  return a;
}
function polynomialGcd(a, b) {
  a = primitive(a);
  b = primitive(b);
  while (b.some(Boolean)) [a, b] = [b, remainder(a, b)];
  return primitive(a);
}
function assertEqual(actual, expected, description) {
  if (JSON.stringify(actual) !== JSON.stringify(expected)) throw Error(description);
}

const { keys, matrix } = buildMatrix();
const selectors = [
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,27,28,30,31,33,40],
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,27,28,30,33,36,40]
];
const at = t => matrix.map(row => row.map(([constant, linear]) => constant + t * linear));
const polynomials = selectors.map(selected => {
  const values = Array.from({ length: 31 }, (_, t) => {
    const numeric = at(BigInt(t));
    return determinant(selected.map(row => numeric[row]));
  });
  const polynomial = interpolate(values);
  const extra = at(31n);
  if (evaluate(polynomial, 31n) !== determinant(selected.map(row => extra[row])))
    throw Error("extra determinant evaluation");
  return polynomial;
});
const expectedGcd = [0n,0n,0n,0n,0n,0n,-1n,-1n,3n,3n,-3n,-3n,1n,1n];
assertEqual(polynomialGcd(...polynomials).map(String), expectedGcd.map(String),
  "gcd differs from t^6 (t-1)^3 (t+1)^4");

const circle = at(1n);
const kernel = [-24,0,0,-8,0,3,0,0,0,0,0,-8,0,0,0,0,-24,0,3,0,0,0,12,0,0,0,0,12,0,6];
for (const row of circle)
  if (row.reduce((sum, value, column) => sum + value * BigInt(kernel[column]), 0n) !== 0n)
    throw Error("circular kernel");
const circleRows = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28,29,30,31,33];
const circleDeterminant = determinant(circleRows.map(row => circle[row].slice(0,29)));
if (circleDeterminant !== -6061057848115200n) throw Error("circular rank-29 minor");

function applyCubic(coefficients, u, v) {
  return [0,1,2].map(output => u.reduce((sum, ui, i) =>
    sum + v.reduce((inner, vj, j) =>
      inner + ui * vj * coefficients[cubicTriples.findIndex(t => sameTriple(output,i,j,t))],
      0n), 0n));
}
function quartic(C, J, v) {
  const applyJ = (direction, u, w) => {
    const coefficients = cubicTriples.map((_, i) =>
      direction.reduce((sum, entry, k) => sum + entry * J[k * cubicTriples.length + i], 0n));
    return applyCubic(coefficients, u, w);
  };
  const F = applyCubic(C, v, v);
  const G = applyJ(v, v, v);
  const first = applyCubic(C, v, G);
  const second = applyJ(F, v, v);
  const third = applyJ(v, v, F);
  return first.map((entry, i) => 2n * entry + 5n * second[i] - 4n * third[i]);
}
const ez = [0n,0n,1n];
const K = kernel.map(BigInt);
const Kz = K.slice(20,30);
const prolonged = quartic(Kz, K, ez);
assertEqual(prolonged.map(String), ["0","0","108"], "circular prolongation");
const circleC = cubicTriples.map(t => {
  const [a, b] = cubicEntry(...t);
  return a + b;
});
for (let column = 0; column < 30; column++) {
  const unit = Array(30).fill(0n);
  unit[column] = 1n;
  if (quartic(circleC, unit, ez)[2] !== 0n) throw Error("normal image functional");
}

const report = {
  status: "passed",
  arithmetic: "exact BigInt coefficients, fraction-free determinants, rational polynomial gcd",
  rows: keys,
  columns: basis,
  full_rank_minors: selectors.map((rows, i) => ({
    rows, polynomial_coefficients_ascending: polynomials[i].map(String)
  })),
  gcd_coefficients_ascending: expectedGcd.map(String),
  circular_kernel: kernel,
  circular_rank_minor: {
    rows: circleRows, columns: Array.from({length:29}, (_, i) => i),
    determinant: String(circleDeterminant)
  },
  circular_prolongation_at_ez: prolonged.map(String)
};
console.log(JSON.stringify(report, null, 2));
