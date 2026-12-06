// Exact Gaussian-integer checks for the small registered Segre formulas.
// Run: node check_segre_integer.mjs
// Integer components are represented by JS numbers. Every intermediate value
// for these three shapes is an integer of absolute value below 1000.
const scalars = [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]]
const zero = [0, 0]

function add([a, b], [c, d]) {
  return [a + c, b + d]
}

function multiply([a, b], [c, d]) {
  return [a * c - b * d, a * d + b * c]
}

function conjugate([a, b]) {
  return [a, -b]
}

function equal([a, b], [c, d]) {
  return a === c && b === d
}

function nonzero(z) {
  return !equal(z, zero)
}

function sum(values) {
  return values.reduce(add, zero)
}

function tensor(left, right) {
  return left.flatMap(x => right.map(y => multiply(x, y)))
}

function normSquared(vector) {
  return vector.reduce((result, [x, y]) => result + x * x + y * y, 0)
}

function numerator(vector) {
  return tensor(vector, vector.map(conjugate))
}

function allVectors(length) {
  if (length === 0) return [[]]
  const tails = allVectors(length - 1)
  return scalars.flatMap(x => tails.map(tail => [x, ...tail]))
}

function requireEqual(left, right, check) {
  if (!equal(left, right)) throw new Error(check)
}

function checkShape(rows, cols) {
  let rankOne = 0
  let products = 0
  let firstCoefficients = 0
  const size = rows * cols
  for (const vector of allVectors(size)) {
    const pivot = vector.findIndex(nonzero)
    if (pivot === -1) continue
    const at = (i, j) => vector[i * cols + j]
    let allMinorsZero = true
    for (let i = 0; i < rows; i++) {
      for (let h = 0; h < rows; h++) {
        for (let j = 0; j < cols; j++) {
          for (let l = 0; l < cols; l++) {
            if (!equal(multiply(at(i, j), at(h, l)), multiply(at(i, l), at(h, j)))) {
              allMinorsZero = false
            }
          }
        }
      }
    }
    const i0 = Math.floor(pivot / cols)
    const j0 = pivot % cols
    const pivotColumn = Array.from({length: rows}, (_, i) => at(i, j0))
    const pivotRow = Array.from({length: cols}, (_, j) => at(i0, j))
    const reconstruction = tensor(pivotColumn, pivotRow)
    const pivotReconstructs = vector.every((v, k) =>
      equal(multiply(vector[pivot], v), reconstruction[k]))
    if (allMinorsZero !== pivotReconstructs) throw new Error("pivot reconstruction")
    rankOne += Number(allMinorsZero)
  }
  const leftVectors = allVectors(rows).filter(v => v.some(nonzero))
  const rightVectors = allVectors(cols).filter(v => v.some(nonzero))
  for (const z of leftVectors) {
    for (const w of rightVectors) {
      products++
      const v = tensor(z, w)
      if (normSquared(v) !== normSquared(z) * normSquared(w)) {
        throw new Error("tensor norm")
      }
      const X = numerator(z)
      const Y = numerator(w)
      const Z = numerator(v)
      const entry = (i, j, h, l) => Z[(i * cols + j) * size + h * cols + l]
      for (let i = 0; i < rows; i++) {
        for (let h = 0; h < rows; h++) {
          const leftTrace = sum(Array.from({length: cols}, (_, j) => entry(i, j, h, j)))
          requireEqual(leftTrace, multiply([normSquared(w), 0], X[i * rows + h]), "left trace")
          for (let j = 0; j < cols; j++) {
            for (let l = 0; l < cols; l++) {
              requireEqual(entry(i, j, h, l), multiply(X[i * rows + h], Y[j * cols + l]),
                "Hermitian tensor")
            }
          }
        }
      }
      for (let j = 0; j < cols; j++) {
        for (let l = 0; l < cols; l++) {
          const rightTrace = sum(Array.from({length: rows}, (_, i) => entry(i, j, i, l)))
          requireEqual(rightTrace, multiply([normSquared(z), 0], Y[j * cols + l]), "right trace")
        }
      }
      const i = z.findIndex(nonzero)
      const j = w.findIndex(nonzero)
      const coefficient = sum(v.filter((_, k) => Math.floor(k / cols) + k % cols === i + j))
      requireEqual(coefficient, multiply(z[i], w[j]), "first convolution coefficient")
      if (!nonzero(coefficient)) throw new Error("first coefficient must be nonzero")
      firstCoefficients++
    }
  }
  return {
    shape: [rows, cols],
    nonzero_matrices: scalars.length ** size - 1,
    matrices_with_all_minors_zero: rankOne,
    products,
    nonzero_lowest_coefficients: firstCoefficients
  }
}

const results = [[2, 2], [2, 3], [3, 2]].map(([rows, cols]) => checkShape(rows, cols))
console.log(JSON.stringify(results, null, 2))
