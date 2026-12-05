// Run from the problem folder with Node.js 18 or later.
import { readFileSync } from 'node:fs';

function normalize(coefficients) {
  while (coefficients.length && coefficients.at(-1) === 0n) coefficients.pop();
  return coefficients;
}

function add(left, right) {
  return normalize(Array.from({ length: Math.max(left.length, right.length) },
    (_, i) => (left[i] ?? 0n) + (right[i] ?? 0n)));
}

function multiply(left, right) {
  if (!left.length || !right.length) return [];
  const product = Array(left.length + right.length - 1).fill(0n);
  for (let i = 0; i < left.length; i++) {
    for (let j = 0; j < right.length; j++) product[i + j] += left[i] * right[j];
  }
  return normalize(product);
}

function substitute(poly, argument) {
  let result = [];
  for (let i = poly.length - 1; i >= 0; i--) {
    result = add([poly[i]], multiply(argument, result));
  }
  return result;
}

function verify(input) {
  const T = [0n, 1n, 1n, 1n];
  const R = n => Array(n).fill(1n);
  const basis = [[1n], R(14), R(33), R(54), multiply(R(14), R(14))];
  if (input.polynomials.length !== basis.length ||
      JSON.stringify(input.row) !== '[0,1,4,14,33,54]') throw Error('certificate shape');
  let expression = [];
  const degrees = [];
  for (let i = 0; i < basis.length; i++) {
    const p = input.polynomials[i].map(BigInt);
    const term = multiply(substitute(p, T), basis[i]);
    degrees.push(term.length - 1);
    expression = add(expression, term);
  }
  if (expression.length !== 2 || expression[0] !== 0n || expression[1] !== 1n) {
    throw Error('the integer polynomial did not reduce to X');
  }
  const sums = new Set();
  for (let i = 0; i < input.row.length; i++) {
    for (let j = i; j < input.row.length; j++) {
      for (let k = j; k < input.row.length; k++) {
        const value = input.row[i] + input.row[j] + input.row[k];
        if (sums.has(value)) throw Error('triple collision');
        sums.add(value);
      }
    }
  }
  return { row: input.row, triple_sums: sums.size, degrees_before_cancellation: degrees,
    normalized_coefficients: expression.map(String) };
}

const file = new URL('./receipts/universal-log-line-decoder.json', import.meta.url);
console.log(JSON.stringify(verify(JSON.parse(readFileSync(file, 'utf8')))));
