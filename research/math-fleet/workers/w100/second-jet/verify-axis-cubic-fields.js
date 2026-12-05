/*
Exact coefficient certificate for axis-equivariant homogeneous cubic fields.

The scalar cubic C_x(v,v,v) is 3 times the ten-parameter expression in
AxisEquivariantPolynomialFields.md. The input variables are x followed by v.
Set F=C_x(v,v)=gradient_v(P/3), G=(derivative_x F)v. The quartic equation is
(derivative_v F)G + 7(derivative_x F)F - 2(derivative_v G)F = 0.

This script reconstructs every integer coefficient, selects minors modulo
1009, evaluates those minors exactly by fraction-free elimination, and
checks each rational nullspace vector against every original row.
The eight planar parameters are the reduced coefficients after the two
Gram identities have eliminated terms H8 and H9.

Run with a current Node.js version supporting BigInt.
*/

function cubicFieldCoefficientMatrix(dimension, parameterCount) {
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
  const allBasis = [
    product(s, z, u, t),
    product(s, z, u, u, u),
    product(z, z, z, u, t),
    product(z, z, z, u, u, u),
    product(s, r, t),
    product(s, r, u, u),
    product(z, z, r, t),
    product(z, z, r, u, u),
    product(z, r, r, u),
    product(r, r, r)
  ];
  const basis = allBasis.slice(0, parameterCount);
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

function verifyAxisCubicFields() {
  const spatial = cubicFieldCoefficientMatrix(3, 10);
  const spatialBasis = modularRowBasis(spatial.matrix);
  if (spatialBasis.rank !== 53) throw Error("Spatial rank mismatch");
  const spatialKernel = exactKernelBasis(spatial.matrix, spatialBasis);
  if (spatialKernel.length !== 2) throw Error("Spatial nullity mismatch");
  const forced = [0, 1, 2, 4, 5, 6, 7, 8, 9];
  for (const parameter of forced) {
    const column = spatial.pairs.findIndex(([i, j]) => i === parameter && j === parameter);
    if (spatialKernel.some(vector => vector[column] !== "0")) throw Error("Spatial diagonal obstruction failed");
  }
  const pureColumn = spatial.pairs.findIndex(([i, j]) => i === 3 && j === 3);
  const pureEntries = spatial.matrix.map((row, i) => row[pureColumn] ?
    {row: i, label: spatial.rowLabels[i], coefficient: row[pureColumn]} : null).filter(Boolean);
  if (pureEntries.length !== 1 || pureEntries[0].coefficient !== 81) throw Error("Pure cubic coefficient mismatch");
  const spatialMinor = spatialBasis.selectedRows.map(i => spatialBasis.pivotColumns.map(j => spatial.matrix[i][j]));
  const spatialDeterminant = exactDeterminant(spatialMinor);
  if (!spatialDeterminant) throw Error("Spatial minor vanishes");

  const planar = cubicFieldCoefficientMatrix(2, 8);
  const planarBasis = modularRowBasis(planar.matrix);
  if (planarBasis.rank !== 30) throw Error("Planar rank mismatch");
  const planarKernel = exactKernelBasis(planar.matrix, planarBasis);
  if (planarKernel.length !== 6) throw Error("Planar nullity mismatch");
  const forcedColumn = planar.pairs.findIndex(([i, j]) => i === 4 && j === 4);
  if (planarKernel.some(vector => vector[forcedColumn] !== "0")) throw Error("Planar diagonal obstruction failed");
  const planarMinor = planarBasis.selectedRows.map(i => planarBasis.pivotColumns.map(j => planar.matrix[i][j]));
  const planarDeterminant = exactDeterminant(planarMinor);
  if (!planarDeterminant) throw Error("Planar minor vanishes");
  const remainingColumns = planar.pairs.map((pair, column) => ({pair, column}))
    .filter(({pair}) => pair.every(parameter => parameter !== 4));
  const remainingMatrix = planar.matrix.map(row => remainingColumns.map(({column}) => row[column]));
  const remainingBasis = modularRowBasis(remainingMatrix);
  if (remainingBasis.rank !== 28) throw Error("Reduced planar rank mismatch");
  const remainingMinor = remainingBasis.selectedRows.map(i => remainingMatrix[i]);
  const remainingDeterminant = exactDeterminant(remainingMinor);
  if (!remainingDeterminant) throw Error("Reduced planar minor vanishes");

  const line = cubicFieldCoefficientMatrix(1, 1);
  if (line.matrix.length !== 1 || line.matrix[0][0] !== 81) throw Error("One-dimensional coefficient mismatch");
  return {
    spatial: {
      rows: spatial.matrix.length, columns: spatial.pairs.length, rank: 53,
      pairs: spatial.pairs, selectedRows: spatialBasis.selectedRows,
      pivotColumns: spatialBasis.pivotColumns, determinant: String(spatialDeterminant),
      kernel: spatialKernel, forcedZeroParameters: forced, pureEntries
    },
    planar: {
      rows: planar.matrix.length, columns: planar.pairs.length, rank: 30,
      pairs: planar.pairs, selectedRows: planarBasis.selectedRows,
      pivotColumns: planarBasis.pivotColumns, determinant: String(planarDeterminant),
      kernel: planarKernel, forcedZeroParameter: 4,
      remainingColumns: remainingColumns.map(item => item.column),
      remainingPairs: remainingColumns.map(item => item.pair), remainingRank: 28,
      remainingSelectedRows: remainingBasis.selectedRows, remainingDeterminant: String(remainingDeterminant)
    },
    line: {rowLabels: line.rowLabels, coefficients: line.matrix}
  };
}

const verification = verifyAxisCubicFields();
console.log(JSON.stringify(verification, null, 2));
