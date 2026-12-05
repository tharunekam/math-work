/*
Independent exact verification for the axis-equivariant homogeneous quadratic field.

For a unit axis a, set s=|x|^2, t=|v|^2, z=<a,x>, u=<a,v>, r=<x,v>.
The scalar cubic is 3 times a linear combination of
s*u*t, s*u^3, z*r*t, z*r*u^2, z^2*u*t, z^2*u^3, r^2*u.
With F=C_x(v,v)=gradient_v(P/3) and G=(derivative_x F)v, the quartic
obstruction is (derivative_v F)G + 7(derivative_x F)F - 2(derivative_v G)F.
All polynomial coefficients are integers. The determinant and nullspace
checks use exact BigInt arithmetic. Modular arithmetic only selects minors.
Run with a current Node.js version supporting BigInt.
*/

function quadraticFieldCertificate(dimension, parameterCount) {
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
    product(s, u, t),
    product(s, u, u, u),
    product(z, r, t),
    product(z, r, u, u),
    product(z, z, u, t),
    product(z, z, u, u, u),
    product(r, r, u)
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

function exactKernelOne(matrix, rowBasis) {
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
  if (free.length !== 1) throw Error("Expected one-dimensional kernel");
  const vector = Array.from({length: columns}, () => fraction(0n));
  vector[free[0]] = fraction(1n);
  pivots.forEach((column, i) => {
    vector[column] = [-a[i][free[0]][0], a[i][free[0]][1]];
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
}

function verifyAxisQuadraticFields() {
  const space = quadraticFieldCertificate(3, 7);
  const spaceBasis = modularRowBasis(space.matrix);
  if (spaceBasis.rank !== 28) throw Error("Spatial rank mismatch");
  const spaceMinor = spaceBasis.selectedRows.map(i => space.matrix[i]);
  const determinant = exactDeterminant(spaceMinor);
  if (!determinant) throw Error("Spatial determinant vanishes");
  const plane = quadraticFieldCertificate(2, 6);
  const planeBasis = modularRowBasis(plane.matrix);
  if (planeBasis.rank !== 20) throw Error("Planar rank mismatch");
  const kernel = exactKernelOne(plane.matrix, planeBasis);
  const firstDiagonal = BigInt(kernel[plane.pairs.findIndex(([i, j]) => i === 0 && j === 0)]);
  const lastDiagonal = BigInt(kernel[plane.pairs.findIndex(([i, j]) => i === 5 && j === 5)]);
  if (firstDiagonal * lastDiagonal >= 0n) throw Error("Planar sign obstruction failed");
  const planarMinor = planeBasis.selectedRows.map(i => planeBasis.pivotColumns.map(j => plane.matrix[i][j]));
  const planarDeterminant = exactDeterminant(planarMinor);
  if (!planarDeterminant) throw Error("Planar determinant vanishes");
  const line = quadraticFieldCertificate(1, 1);
  const lineCoefficients = line.matrix.map(row => row[0]);
  if (!lineCoefficients.some(value => value !== 0)) throw Error("One-dimensional coefficient vanished");
  return {
    spatial: {rows:space.matrix.length, columns:28, rank:28, selectedRows:spaceBasis.selectedRows, rowLabels:spaceBasis.selectedRows.map(i => space.rowLabels[i]), determinant:String(determinant)},
    planar: {rows:plane.matrix.length, columns:21, rank:20, pairs:plane.pairs, kernel, firstDiagonal:String(firstDiagonal), lastDiagonal:String(lastDiagonal), selectedRows:planeBasis.selectedRows, pivotColumns:planeBasis.pivotColumns, determinant:String(planarDeterminant)},
    line: {rows:line.rowLabels, coefficients:lineCoefficients}
  };
}

const verification = verifyAxisQuadraticFields();
console.log(JSON.stringify(verification, null, 2));
