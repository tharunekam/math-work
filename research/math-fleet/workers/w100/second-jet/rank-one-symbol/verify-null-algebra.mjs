// Run with node verify-null-algebra.mjs.
const basis = ['x', 'y', 'a', 'b', 'c', 't', 's']
const dimension = basis.length
const zero = () => Array(dimension).fill(0)
const vector = name => basis.map(entry => Number(entry === name))
const table = basis.map(() => basis.map(zero))
const gram = basis.map(zero)

for (const [left, right, value, factor] of [
  ['x', 'x', 'a', 1], ['y', 'y', 'b', 1], ['x', 'y', 'c', 1],
  ['x', 'c', 't', 1], ['y', 'c', 's', 1],
  ['x', 'b', 's', -2], ['y', 'a', 't', -2]
]) {
  const i = basis.indexOf(left)
  const j = basis.indexOf(right)
  table[i][j] = table[j][i] = vector(value).map(value => factor * value)
}
for (const [left, right, value] of [
  ['a', 'b', -2], ['c', 'c', 1], ['x', 's', 1], ['y', 't', 1]
]) {
  const i = basis.indexOf(left)
  const j = basis.indexOf(right)
  gram[i][j] = gram[j][i] = value
}

function multiply(left, right) {
  const product = zero()
  for (let i = 0; i < dimension; i++) {
    for (let j = 0; j < dimension; j++) {
      for (let k = 0; k < dimension; k++) {
        product[k] += left[i] * right[j] * table[i][j][k]
      }
    }
  }
  return product
}
function pair(left, right) {
  return left.reduce((sum, a, i) =>
    sum + a * right.reduce((sum, b, j) => sum + gram[i][j] * b, 0), 0)
}
function determinant(matrix) {
  if (matrix.length === 1) return matrix[0][0]
  return matrix[0].reduce((sum, value, j) => {
    if (value === 0) return sum
    const minor = matrix.slice(1).map(row => row.filter((_, k) => k !== j))
    return sum + (j % 2 === 0 ? 1 : -1) * value * determinant(minor)
  }, 0)
}
let triples = 0
for (const x of basis.map(vector)) {
  for (const y of basis.map(vector)) {
    for (const z of basis.map(vector)) {
      const xy = multiply(x, y)
      const yz = multiply(y, z)
      const zx = multiply(z, x)
      if (pair(xy, z) !== pair(x, yz)) throw new Error('Invariant form failed')
      const p = multiply(xy, z)
      const q = multiply(yz, x)
      const r = multiply(zx, y)
      if (p.some((v, i) => v + q[i] + r[i] !== 0)) throw new Error('Jacobi identity failed')
      triples++
    }
  }
}
const triple = multiply(vector('x'), multiply(vector('x'), vector('y')))
if (triple.join() !== vector('t').join()) throw new Error('Nonzero triple product disappeared')
const gramDeterminant = determinant(gram)
if (gramDeterminant === 0) throw new Error('Degenerate form')
console.log(JSON.stringify({dimension, gramDeterminant, basisTriples: triples, nonzeroTriple: 'x(xy) = t'}))
