#!/usr/bin/env node
"use strict";

// Reconstruct the quartic equation directly from symmetric tensor components.
// Every polynomial coefficient, rational elimination and determinant is exact.

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function addTerm(polynomial, monomial, coefficient) {
  const value = (polynomial.get(monomial) || 0n) + coefficient;
  if (value === 0n) polynomial.delete(monomial);
  else polynomial.set(monomial, value);
}

function variable(index) {
  return new Map([[String(index), 1n]]);
}

function add(...polynomials) {
  const result = new Map();
  for (const polynomial of polynomials)
    for (const [monomial, coefficient] of polynomial)
      addTerm(result, monomial, coefficient);
  return result;
}

function scale(coefficient, polynomial) {
  const result = new Map();
  for (const [monomial, value] of polynomial)
    addTerm(result, monomial, coefficient * value);
  return result;
}

function multiply(left, right) {
  const result = new Map();
  for (const [leftMonomial, leftCoefficient] of left) {
    for (const [rightMonomial, rightCoefficient] of right) {
      const indices = [...(leftMonomial ? leftMonomial.split(",") : []),
        ...(rightMonomial ? rightMonomial.split(",") : [])];
      indices.sort((a, b) => Number(a) - Number(b));
      addTerm(result, indices.join(","), leftCoefficient * rightCoefficient);
    }
  }
  return result;
}

function product(...factors) {
  return factors.reduce(multiply, new Map([["", 1n]]));
}

function derivative(polynomial, index) {
  const result = new Map();
  for (const [monomial, coefficient] of polynomial) {
    const indices = monomial ? monomial.split(",").map(Number) : [];
    const count = indices.filter(value => value === index).length;
    if (count === 0) continue;
    indices.splice(indices.indexOf(index), 1);
    addTerm(result, indices.join(","), BigInt(count) * coefficient);
  }
  return result;
}

function dot(left, right) {
  return add(...left.map((entry, index) => multiply(entry, right[index])));
}

function coefficientMatrix(degree) {
  const dimension = 3;
  const x = Array.from({length: dimension}, (_, i) => variable(i));
  const v = Array.from({length: dimension}, (_, i) => variable(dimension + i));
  const s = dot(x, x);
  const t = dot(v, v);
  const z = x[2];
  const u = v[2];
  const r = dot(x, v);
  const delta = add(product(x[0], v[1]), scale(-1n, product(x[1], v[0])));
  const terms = degree === 2 ? [
    product(s, u, t), product(s, u, u, u),
    product(z, r, t), product(z, r, u, u),
    product(z, z, u, t), product(z, z, u, u, u),
    product(r, r, u),
    scale(2n, product(delta, z, u, u)),
    scale(2n, product(delta, z, t)),
    scale(2n, product(delta, r, u))
  ] : [
    product(s, z, u, t), product(s, z, u, u, u),
    product(z, z, z, u, t), product(z, z, z, u, u, u),
    product(s, r, t), product(s, r, u, u),
    product(z, z, r, t), product(z, z, r, u, u),
    product(z, r, r, u), product(r, r, r),
    scale(2n, product(delta, s, t)),
    scale(2n, product(delta, s, u, u)),
    scale(2n, product(delta, z, z, t)),
    scale(2n, product(delta, z, z, u, u)),
    scale(2n, product(delta, z, r, u)),
    scale(2n, product(delta, r, r))
  ];
  assert(degree === 2 || degree === 3, "unsupported degree");
  const parameterCount = terms.length;
  const scalarThird = add(...terms.map((term, i) =>
    multiply(variable(2 * dimension + i), term)));

  // C(v,v,v) = 3*scalarThird, hence C_ijk = (1/2)*d_i d_j d_k scalarThird.
  const tensor = new Map();
  for (let i = 0; i < dimension; i++) {
    for (let j = i; j < dimension; j++) {
      for (let k = j; k < dimension; k++) {
        const value = derivative(derivative(
          derivative(scalarThird, dimension + i), dimension + j), dimension + k);
        assert([...value.values()].every(coefficient => coefficient % 2n === 0n),
          "noninteger tensor coordinate");
        tensor.set([i, j, k].join(","),
          new Map([...value].map(([monomial, coefficient]) => [monomial, coefficient / 2n])));
      }
    }
  }

  function component(i, j, k) {
    return tensor.get([i, j, k].sort((a, b) => a - b).join(","));
  }

  function applyC(left, right) {
    return Array.from({length: dimension}, (_, i) => {
      const summands = [];
      for (let j = 0; j < dimension; j++)
        for (let k = 0; k < dimension; k++)
          summands.push(product(component(i, j, k), left[j], right[k]));
      return add(...summands);
    });
  }

  function applyJ(direction, left, right) {
    return Array.from({length: dimension}, (_, i) => {
      const summands = [];
      for (let l = 0; l < dimension; l++)
        for (let j = 0; j < dimension; j++)
          for (let k = 0; k < dimension; k++)
            summands.push(product(derivative(component(i, j, k), l),
              direction[l], left[j], right[k]));
      return add(...summands);
    });
  }

  const F = applyC(v, v);
  const G = applyJ(v, v, v);
  const first = applyC(v, G);
  const second = applyJ(F, v, v);
  const third = applyJ(v, v, F);
  const quartic = first.map((entry, i) =>
    add(scale(2n, entry), scale(5n, second[i]), scale(-4n, third[i])));

  const pairs = [];
  for (let i = 0; i < parameterCount; i++)
    for (let j = i; j < parameterCount; j++)
      pairs.push([i, j]);
  const rowMap = new Map();
  for (let output = 0; output < dimension; output++) {
    for (const [monomial, coefficient] of quartic[output]) {
      const indices = monomial.split(",").map(Number);
      const parameters = indices.filter(i => i >= 2 * dimension).map(i => i - 2 * dimension);
      assert(parameters.length === 2, "unexpected parameter degree");
      const coordinateIndices = indices.filter(i => i < 2 * dimension);
      assert(coordinateIndices.filter(i => i < dimension).length === 2 * degree - 1,
        "unexpected base degree");
      assert(coordinateIndices.filter(i => i >= dimension).length === 4,
        "unexpected input degree");
      const column = pairs.findIndex(([i, j]) => i === parameters[0] && j === parameters[1]);
      assert(column >= 0, "missing parameter pair");
      const label = [output, ...coordinateIndices].join(",");
      if (!rowMap.has(label)) rowMap.set(label, Array(pairs.length).fill(0n));
      rowMap.get(label)[column] += coefficient;
    }
  }
  return {degree, parameterCount, pairs, rows: [...rowMap.values()], labels: [...rowMap.keys()]};
}

function gcd(left, right) {
  left = left < 0n ? -left : left;
  right = right < 0n ? -right : right;
  while (right !== 0n) [left, right] = [right, left % right];
  return left;
}

function fraction(numerator, denominator = 1n) {
  assert(denominator !== 0n, "zero denominator");
  if (denominator < 0n) {
    numerator = -numerator;
    denominator = -denominator;
  }
  const divisor = gcd(numerator, denominator);
  return [numerator / divisor, denominator / divisor];
}

function subtractFractions(left, right) {
  return fraction(left[0] * right[1] - right[0] * left[1], left[1] * right[1]);
}

function multiplyFractions(left, right) {
  return fraction(left[0] * right[0], left[1] * right[1]);
}

function divideFractions(left, right) {
  return fraction(left[0] * right[1], left[1] * right[0]);
}

function rationalKernel(integerRows) {
  const columns = integerRows[0].length;
  const rows = integerRows.map(row => row.map(value => fraction(value)));
  const pivots = [];
  let nextRow = 0;
  for (let column = 0; column < columns; column++) {
    let pivot = nextRow;
    while (pivot < rows.length && rows[pivot][column][0] === 0n) pivot++;
    if (pivot === rows.length) continue;
    [rows[pivot], rows[nextRow]] = [rows[nextRow], rows[pivot]];
    const leading = rows[nextRow][column];
    rows[nextRow] = rows[nextRow].map(value => divideFractions(value, leading));
    for (let i = 0; i < rows.length; i++) {
      if (i === nextRow || rows[i][column][0] === 0n) continue;
      const factor = rows[i][column];
      rows[i] = rows[i].map((value, j) =>
        subtractFractions(value, multiplyFractions(factor, rows[nextRow][j])));
    }
    pivots.push(column);
    nextRow++;
  }
  const basis = [];
  for (let free = 0; free < columns; free++) {
    if (pivots.includes(free)) continue;
    const vector = Array.from({length: columns}, () => [0n, 1n]);
    vector[free] = [1n, 1n];
    for (let i = 0; i < pivots.length; i++)
      vector[pivots[i]] = [-rows[i][free][0], rows[i][free][1]];
    const denominator = vector.reduce(
      (lcm, value) => lcm / gcd(lcm, value[1]) * value[1], 1n);
    let integerVector = vector.map(value => value[0] * (denominator / value[1]));
    const divisor = integerVector.reduce(gcd, 0n);
    integerVector = integerVector.map(value => value / divisor);
    basis.push(integerVector);
  }
  return {rank: pivots.length, pivots, basis};
}

// The small prime only selects rows. Nonzero integer determinants certify them.
function independentRows(integerRows) {
  const prime = 1009;
  const normalize = value => ((value % prime) + prime) % prime;
  function inverse(value) {
    let result = 1;
    let exponent = prime - 2;
    while (exponent > 0) {
      if (exponent % 2 === 1) result = result * value % prime;
      value = value * value % prime;
      exponent = Math.floor(exponent / 2);
    }
    return result;
  }
  const basis = [];
  const pivots = [];
  const selected = [];
  for (let index = 0; index < integerRows.length; index++) {
    const row = integerRows[index].map(value => normalize(Number(value % BigInt(prime))));
    for (let i = 0; i < basis.length; i++) {
      const factor = row[pivots[i]];
      for (let j = pivots[i]; j < row.length; j++)
        row[j] = normalize(row[j] - factor * basis[i][j]);
    }
    const pivot = row.findIndex(value => value !== 0);
    if (pivot < 0) continue;
    const multiplier = inverse(row[pivot]);
    for (let j = pivot; j < row.length; j++) row[j] = row[j] * multiplier % prime;
    basis.push(row);
    pivots.push(pivot);
    selected.push(index);
  }
  return selected;
}

function determinant(integerMatrix) {
  const rows = integerMatrix.map(row => [...row]);
  let previous = 1n;
  let sign = 1n;
  for (let column = 0; column < rows.length - 1; column++) {
    let pivot = column;
    while (pivot < rows.length && rows[pivot][column] === 0n) pivot++;
    if (pivot === rows.length) return 0n;
    if (pivot !== column) {
      [rows[pivot], rows[column]] = [rows[column], rows[pivot]];
      sign = -sign;
    }
    const leading = rows[column][column];
    for (let i = column + 1; i < rows.length; i++) {
      for (let j = column + 1; j < rows.length; j++) {
        const numerator = leading * rows[i][j] - rows[i][column] * rows[column][j];
        assert(numerator % previous === 0n, "inexact Bareiss division");
        rows[i][j] = numerator / previous;
      }
      rows[i][column] = 0n;
    }
    previous = leading;
  }
  return sign * rows.at(-1).at(-1);
}

function certify(data) {
  const selected = independentRows(data.rows);
  const kernel = rationalKernel(selected.map(i => data.rows[i]));
  assert(kernel.rank === selected.length, "selected row rank mismatch");
  const minor = determinant(selected.map(i => kernel.pivots.map(j => data.rows[i][j])));
  assert(minor !== 0n, "zero selected minor");
  for (const vector of kernel.basis)
    for (const row of data.rows)
      assert(row.reduce((sum, entry, j) => sum + entry * vector[j], 0n) === 0n,
        "kernel vector fails an original coefficient equation");
  assert(kernel.rank + kernel.basis.length === data.pairs.length, "kernel dimension mismatch");
  return {
    rank: kernel.rank,
    basis: kernel.basis,
    receipt: {
      row_count: data.rows.length,
      column_count: data.pairs.length,
      parameter_pairs: data.pairs,
      rank: kernel.rank,
      selected_rows: selected,
      selected_row_labels: selected.map(i => data.labels[i]),
      selected_columns: kernel.pivots,
      determinant: String(minor),
      kernel_basis: kernel.basis.map(vector => vector.map(String)),
      all_original_rows_checked: true
    }
  };
}

function pairIndex(data, first, second) {
  const smaller = Math.min(first, second);
  const larger = Math.max(first, second);
  const index = data.pairs.findIndex(([i, j]) => i === smaller && j === larger);
  assert(index >= 0, "missing product coordinate");
  return index;
}

const quadratic = coefficientMatrix(2);
const quadraticCertificate = certify(quadratic);
assert(quadraticCertificate.rank === 54 && quadraticCertificate.basis.length === 1,
  "quadratic rank mismatch");
const qVector = quadraticCertificate.basis[0];
const q00 = qVector[pairIndex(quadratic, 0, 0)];
const q01 = qVector[pairIndex(quadratic, 0, 1)];
const q11 = qVector[pairIndex(quadratic, 1, 1)];
const rankOneObstruction = q00 * q11 - q01 * q01;
assert(rankOneObstruction !== 0n, "quadratic rank-one obstruction vanishes");

const cubic = coefficientMatrix(3);
const cubicCertificate = certify(cubic);
assert(cubicCertificate.rank === 104, "cubic rank mismatch");
const index44 = pairIndex(cubic, 4, 4);
const index99 = pairIndex(cubic, 9, 9);
const index1010 = pairIndex(cubic, 10, 10);
const index410 = pairIndex(cubic, 4, 10);
const active = cubicCertificate.basis.filter(vector =>
  vector[index44] !== 0n || vector[index99] !== 0n || vector[index1010] !== 0n);
assert(active.length === 1, "diagonal coordinates need one shared kernel coordinate");
const diagonalGenerator = active[0];
assert(diagonalGenerator[index44] !== 0n && diagonalGenerator[index99] !== 0n &&
  diagonalGenerator[index1010] !== 0n, "vanishing diagonal multiplier");
assert(cubicCertificate.basis.every(vector => vector[index410] === 0n),
  "missing cubic cross-product constraint");

// The rank-one relation m_44*m_10,10 = m_4,10^2 then forces the common
// coordinate to vanish. Thus parameters 4, 9 and 10 are zero.
const removed = [4, 9, 10];
const columns = cubic.pairs.map((pair, index) => ({pair, index})).filter(({pair}) =>
  !pair.some(parameter => removed.includes(parameter)));
const reduced = {
  rows: cubic.rows.map(row => columns.map(({index}) => row[index])),
  labels: cubic.labels,
  pairs: columns.map(({pair}) => pair)
};
const reducedCertificate = certify(reduced);
assert(reducedCertificate.rank === 90 && reducedCertificate.basis.length === 1,
  "reduced cubic rank mismatch");
const diagonalColumns = reduced.pairs.map((pair, index) => ({pair, index}))
  .filter(({pair}) => pair[0] === pair[1]).map(({index}) => index);
assert(reducedCertificate.basis.every(vector =>
  diagonalColumns.every(index => vector[index] === 0n)), "remaining square coordinate");

// Independently verify the exact invariant relation used for the basis lists.
{
  const x = [variable(0), variable(1), variable(2)];
  const v = [variable(3), variable(4), variable(5)];
  const s = dot(x, x), t = dot(v, v), z = x[2], u = v[2], r = dot(x, v);
  const delta = add(product(x[0], v[1]), scale(-1n, product(x[1], v[0])));
  const relation = add(product(delta, delta), scale(-1n, product(s, t)),
    product(s, u, u), product(z, z, t), scale(-2n, product(z, r, u)), product(r, r));
  assert(relation.size === 0, "rotation invariant relation");
}

const receipt = {
  status: "passed",
  arithmetic: "BigInt polynomial coefficients, exact rational kernels and integer determinants",
  dimension: 3,
  symmetry: "SO(2) rotations fixing a unit axis",
  scalar_convention: "C_x(v,v,v)=3*sum(alpha_i*H_i)",
  variable_convention: "s=|x|^2,t=|v|^2,z=x2,u=v2,r=<x,v>,delta=x0*v1-x1*v0",
  quadratic: {
    ...quadraticCertificate.receipt,
    kernel_coordinates_00_01_11: [q00, q01, q11].map(String),
    rank_one_obstruction: String(rankOneObstruction)
  },
  cubic: {
    ...cubicCertificate.receipt,
    zero_cross_product: [4, 10],
    shared_diagonal_parameters: [4, 9, 10],
    shared_diagonal_multipliers: [index44, index99, index1010]
      .map(index => String(diagonalGenerator[index])),
    reduced_after_zero_parameters: reducedCertificate.receipt,
    all_remaining_kernel_diagonals_zero: true
  },
  invariant_relation_verified: true
};
console.log(JSON.stringify(receipt, null, 2));
