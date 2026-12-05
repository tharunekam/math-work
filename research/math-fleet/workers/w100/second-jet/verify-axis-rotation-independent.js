/*
Independent scalar-derivative verification of the rotational-axis polynomial result.

The fixed axis is e2 and delta=x0*v1-x1*v0. The quadratic and cubic bases
are recorded in RotationalAxisPolynomialFields.md. For P=C_x(v,v,v),
F=gradient_v(P/3), G=(derivative_x F)v, the quartic equation becomes
(derivative_v F)G + 7(derivative_x F)F - 2(derivative_v G)F = 0.

All polynomial coefficient operations assert exact integer range.
The rank minors and nullspace arithmetic use BigInt. Every kernel vector
is checked against every original coefficient row. Modular arithmetic
only selects the exact rank minors. This reconstruction uses scalar
differentiation independently of the tensor-component implementation.

Run with a current Node.js version supporting BigInt.
*/

function rotationalFieldMatrix(degree) {
  const dimension = 3;
  const variableCount = 2 * dimension;
  const zeroExponent = Array(variableCount).fill(0);
  const key = exponents => exponents.join(",");
  const constant = value => new Map([[key(zeroExponent), value]]);
  function variable(index) {
    const exponents = zeroExponent.slice();
    exponents[index] = 1;
    return new Map([[key(exponents), 1]]);
  }
  function add(left, right, scale = 1) {
    const result = new Map(left);
    for (const [monomial, coefficient] of right) {
      const value = (result.get(monomial) || 0) + scale * coefficient;
      if (!Number.isSafeInteger(value)) throw Error("Polynomial coefficient exceeded exact integer range");
      if (value) result.set(monomial, value);
      else result.delete(monomial);
    }
    return result;
  }
  function multiply(left, right) {
    const result = new Map();
    for (const [leftKey, leftCoefficient] of left) {
      const leftExponents = leftKey.split(",").map(Number);
      for (const [rightKey, rightCoefficient] of right) {
        const rightExponents = rightKey.split(",").map(Number);
        const monomial = key(leftExponents.map((value, i) => value + rightExponents[i]));
        const value = (result.get(monomial) || 0) + leftCoefficient * rightCoefficient;
        if (!Number.isSafeInteger(value)) throw Error("Polynomial coefficient exceeded exact integer range");
      if (value) result.set(monomial, value);
        else result.delete(monomial);
      }
    }
    return result;
  }
  function product(...factors) {
    return factors.reduce(multiply, constant(1));
  }
  function derivative(polynomial, index) {
    const result = new Map();
    for (const [monomial, coefficient] of polynomial) {
      const exponents = monomial.split(",").map(Number);
      if (!exponents[index]) continue;
      const value = coefficient * exponents[index];
      if (!Number.isSafeInteger(value)) throw Error("Derivative coefficient exceeded exact integer range");
      exponents[index]--;
      result.set(key(exponents), value);
    }
    return result;
  }
  const x = Array.from({length: dimension}, (_, i) => variable(i));
  const v = Array.from({length: dimension}, (_, i) => variable(dimension + i));
  const s = x.reduce((result, coordinate) => add(result, product(coordinate, coordinate)), new Map());
  const t = v.reduce((result, coordinate) => add(result, product(coordinate, coordinate)), new Map());
  const r = x.reduce((result, coordinate, i) => add(result, product(coordinate, v[i])), new Map());
  const z = x[dimension - 1];
  const u = v[dimension - 1];
  const delta = add(product(x[0], v[1]), product(x[1], v[0]), -1);
  const twiceDelta = product(constant(2), delta);
  const quadraticBasis = [
    product(s, u, t),
    product(s, u, u, u),
    product(z, r, t),
    product(z, r, u, u),
    product(z, z, u, t),
    product(z, z, u, u, u),
    product(r, r, u),
    product(twiceDelta, z, u, u),
    product(twiceDelta, z, t),
    product(twiceDelta, r, u)
  ];
  const cubicBasis = [
    product(s, z, u, t),
    product(s, z, u, u, u),
    product(z, z, z, u, t),
    product(z, z, z, u, u, u),
    product(s, r, t),
    product(s, r, u, u),
    product(z, z, r, t),
    product(z, z, r, u, u),
    product(z, r, r, u),
    product(r, r, r),
    product(twiceDelta, s, t),
    product(twiceDelta, s, u, u),
    product(twiceDelta, z, z, t),
    product(twiceDelta, z, z, u, u),
    product(twiceDelta, z, r, u),
    product(twiceDelta, r, r)
  ];
  const basis = degree === 2 ? quadraticBasis : cubicBasis;
  const parameterCount = basis.length;
  let gram = add(product(s, t), product(s, u, u), -1);
  gram = add(gram, product(z, z, t), -1);
  gram = add(gram, product(z, u, r), 2);
  gram = add(gram, product(r, r), -1);
  if (add(product(delta, delta), gram, -1).size) throw Error("Transverse Gram identity failed");
  const F = basis.map(polynomial => v.map((_, i) => derivative(polynomial, dimension + i)));
  const G = F.map(vector => vector.map(polynomial =>
    x.reduce((result, _, j) => add(result, product(derivative(polynomial, j), v[j])), new Map())));
  const pairs = [];
  for (let p = 0; p < parameterCount; p++) {
    for (let q = p; q < parameterCount; q++) pairs.push([p, q]);
  }
  const rows = new Map();
  for (let column = 0; column < pairs.length; column++) {
    const [p, q] = pairs[column];
    const orders = p === q ? [[p, q]] : [[p, q], [q, p]];
    for (let i = 0; i < dimension; i++) {
      let polynomial = new Map();
      for (const [a, b] of orders) {
        for (let j = 0; j < dimension; j++) {
          polynomial = add(polynomial, product(derivative(F[a][i], dimension + j), G[b][j]));
          polynomial = add(polynomial, product(derivative(F[a][i], j), F[b][j]), 7);
          polynomial = add(polynomial, product(derivative(G[a][i], dimension + j), F[b][j]), -2);
        }
      }
      for (const [monomial, coefficient] of polynomial) {
        const label = i + ":" + monomial;
        if (!rows.has(label)) rows.set(label, Array(pairs.length).fill(0));
        rows.get(label)[column] = coefficient;
      }
    }
  }
  const rowLabels = [...rows.keys()].sort();
  const matrix = rowLabels.map(label => rows.get(label));
  return {dimension, parameterCount, pairs, rowLabels, matrix};
}

function modularRowBasis(matrix, prime = 1009) {
  const normalize = value => ((value % prime) + prime) % prime;
  function inverse(value) {
    let power = prime - 2;
    let base = normalize(value);
    let result = 1;
    while (power) {
      if (power % 2) result = result * base % prime;
      base = base * base % prime;
      power = Math.floor(power / 2);
    }
    return result;
  }
  const basis = [];
  const selectedRows = [];
  for (let index = 0; index < matrix.length; index++) {
    const row = matrix[index].map(normalize);
    for (const {pivot, values} of basis) {
      const factor = row[pivot];
      if (!factor) continue;
      for (let column = pivot; column < row.length; column++) {
        row[column] = normalize(row[column] - factor * values[column]);
      }
    }
    const pivot = row.findIndex(value => value !== 0);
    if (pivot < 0) continue;
    const scale = inverse(row[pivot]);
    for (let column = pivot; column < row.length; column++) row[column] = row[column] * scale % prime;
    basis.push({pivot, values: row});
    basis.sort((a, b) => a.pivot - b.pivot);
    selectedRows.push(index);
  }
  return {prime, rank: basis.length, selectedRows, pivotColumns: basis.map(row => row.pivot)};
}

function exactDeterminant(matrix) {
  const a = matrix.map(row => row.map(BigInt));
  let previousPivot = 1n;
  let sign = 1n;
  for (let k = 0; k < a.length - 1; k++) {
    const swap = a.findIndex((row, i) => i >= k && row[k] !== 0n);
    if (swap < 0) return 0n;
    if (swap !== k) {
      [a[k], a[swap]] = [a[swap], a[k]];
      sign = -sign;
    }
    const pivot = a[k][k];
    for (let i = k + 1; i < a.length; i++) {
      for (let j = k + 1; j < a.length; j++) {
        const numerator = a[i][j] * pivot - a[i][k] * a[k][j];
        if (numerator % previousPivot !== 0n) throw Error("Nonexact Bareiss division");
        a[i][j] = numerator / previousPivot;
      }
      a[i][k] = 0n;
    }
    previousPivot = pivot;
  }
  return sign * a[a.length - 1][a.length - 1];
}

function exactKernelBasis(matrix, rowBasis) {
  function gcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function fraction(numerator, denominator = 1n) {
    if (denominator < 0n) [numerator, denominator] = [-numerator, -denominator];
    const divisor = gcd(numerator, denominator);
    return [numerator / divisor, denominator / divisor];
  }
  const subtract = (a, b) => fraction(a[0] * b[1] - b[0] * a[1], a[1] * b[1]);
  const multiply = (a, b) => fraction(a[0] * b[0], a[1] * b[1]);
  const divide = (a, b) => fraction(a[0] * b[1], a[1] * b[0]);
  const a = rowBasis.selectedRows.map(index => matrix[index].map(value => fraction(BigInt(value))));
  const columns = a[0].length;
  const pivots = [];
  let row = 0;
  for (let column = 0; column < columns && row < a.length; column++) {
    const swap = a.findIndex((values, i) => i >= row && values[column][0] !== 0n);
    if (swap < 0) continue;
    [a[row], a[swap]] = [a[swap], a[row]];
    const pivot = a[row][column];
    a[row] = a[row].map(value => divide(value, pivot));
    for (let i = 0; i < a.length; i++) {
      if (i === row || a[i][column][0] === 0n) continue;
      const factor = a[i][column];
      a[i] = a[i].map((value, j) => subtract(value, multiply(factor, a[row][j])));
    }
    pivots.push(column);
    row++;
  }
  const free = Array.from({length: columns}, (_, i) => i).filter(i => !pivots.includes(i));
  return free.map(freeColumn => {
  const vector = Array.from({length: columns}, () => fraction(0n));
  vector[freeColumn] = fraction(1n);
  pivots.forEach((column, i) => {
    vector[column] = [-a[i][freeColumn][0], a[i][freeColumn][1]];
  });
  const denominator = vector.reduce((value, entry) => value / gcd(value, entry[1]) * entry[1], 1n);
  let integers = vector.map(entry => entry[0] * (denominator / entry[1]));
  const divisor = integers.reduce(gcd);
  integers = integers.map(value => value / divisor);
  for (const coefficients of matrix) {
    const result = coefficients.reduce((value, coefficient, i) => value + BigInt(coefficient) * integers[i], 0n);
    if (result !== 0n) throw Error("Kernel verification failed");
  }
  return integers.map(String);
  });
}

function verifyRotationEquivariantFields() {
  function minorDeterminant(matrix, rowBasis) {
    const minor = rowBasis.selectedRows.map(i => rowBasis.pivotColumns.map(j => matrix[i][j]));
    const determinant = exactDeterminant(minor);
    if (!determinant) throw Error("Exact rank minor vanishes");
    return String(determinant);
  }
  const quadratic = rotationalFieldMatrix(2);
  const quadraticBasis = modularRowBasis(quadratic.matrix);
  if (quadraticBasis.rank !== 54) throw Error("Quadratic rank mismatch");
  const quadraticKernel = exactKernelBasis(quadratic.matrix, quadraticBasis);
  if (quadraticKernel.length !== 1) throw Error("Quadratic nullity mismatch");
  const pairColumn = (data, i, j) => data.pairs.findIndex(([p, q]) => p === i && q === j);
  const q = quadraticKernel[0];
  const q00 = BigInt(q[pairColumn(quadratic, 0, 0)]);
  const q01 = BigInt(q[pairColumn(quadratic, 0, 1)]);
  const q11 = BigInt(q[pairColumn(quadratic, 1, 1)]);
  const rankOneMinor = q00 * q11 - q01 * q01;
  if (!rankOneMinor) throw Error("Quadratic rank-one obstruction failed");

  const cubic = rotationalFieldMatrix(3);
  const cubicBasis = modularRowBasis(cubic.matrix);
  if (cubicBasis.rank !== 104) throw Error("Cubic rank mismatch");
  const cubicKernel = exactKernelBasis(cubic.matrix, cubicBasis);
  if (cubicKernel.length !== 32) throw Error("Cubic nullity mismatch");
  const cross = pairColumn(cubic, 4, 10);
  const firstDiagonal = pairColumn(cubic, 4, 4);
  const otherDiagonals = [pairColumn(cubic, 9, 9), pairColumn(cubic, 10, 10)];
  if (cubicKernel.some(vector => vector[cross] !== "0")) throw Error("Cubic cross coordinate does not vanish");
  const reference = cubicKernel.find(vector => vector[firstDiagonal] !== "0");
  if (!reference || otherDiagonals.some(column => reference[column] === "0")) throw Error("Missing cubic diagonal obstruction");
  for (const vector of cubicKernel) {
    for (const column of otherDiagonals) {
      if (BigInt(vector[column]) * BigInt(reference[firstDiagonal]) !==
          BigInt(vector[firstDiagonal]) * BigInt(reference[column])) {
        throw Error("Cubic diagonal proportionality failed");
      }
    }
  }
  const remainingColumns = cubic.pairs.map((pair, column) => ({pair, column}))
    .filter(({pair}) => pair.every(parameter => ![4, 9, 10].includes(parameter)));
  const remainingMatrix = cubic.matrix.map(row => remainingColumns.map(({column}) => row[column]));
  const remainingBasis = modularRowBasis(remainingMatrix);
  if (remainingBasis.rank !== 90) throw Error("Reduced cubic rank mismatch");
  const remainingKernel = exactKernelBasis(remainingMatrix, remainingBasis);
  if (remainingKernel.length !== 1) throw Error("Reduced cubic nullity mismatch");
  for (const vector of remainingKernel) {
    remainingColumns.forEach(({pair: [p, q]}, column) => {
      if (p === q && vector[column] !== "0") throw Error("Reduced cubic diagonal obstruction failed");
    });
  }
  return {
    method: "independent scalar differentiation with exact integer polynomial coefficients",
    kernel_validation: "every exact kernel vector tested against every original integer row",
    gram_identity_verified: true,
    quadratic: {
      rows: quadratic.matrix.length, columns: 55, rank: 54, nullity: 1,
      selectedRows: quadraticBasis.selectedRows, pivotColumns: quadraticBasis.pivotColumns,
      determinant: minorDeterminant(quadratic.matrix, quadraticBasis),
      kernel00: String(q00), kernel01: String(q01), kernel11: String(q11),
      rankOneMinor: String(rankOneMinor)
    },
    cubic: {
      rows: cubic.matrix.length, columns: 136, rank: 104, nullity: 32,
      selectedRows: cubicBasis.selectedRows, pivotColumns: cubicBasis.pivotColumns,
      determinant: minorDeterminant(cubic.matrix, cubicBasis),
      zeroCrossPair: [4, 10], proportionalDiagonalPairs: [[4, 4], [9, 9], [10, 10]],
      diagonalReference: [reference[firstDiagonal], ...otherDiagonals.map(column => reference[column])],
      forcedZeroParameters: [4, 9, 10],
      remainingColumns: remainingColumns.map(item => item.column),
      remainingRows: remainingMatrix.length, remainingColumnCount: 91, remainingRank: 90, remainingNullity: 1,
      remainingSelectedRows: remainingBasis.selectedRows, remainingPivotColumns: remainingBasis.pivotColumns,
      remainingDeterminant: minorDeterminant(remainingMatrix, remainingBasis),
      remainingKernelDiagonalsZero: true
    }
  };
}

const verification = verifyRotationEquivariantFields();
console.log(JSON.stringify(verification, null, 2));
