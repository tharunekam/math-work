// Run with node verify_simplex_ftc.mjs. All integrations use exact integers.
// This finite check is independent of the Lean kernel. It tests the orientation
// and normalization of both facets in W863SimplexFTC.integral_coordinate_derivative.
//
// For dimension d and a monomial with exponents a, the simplex moment is
// prod(a_j!)/(d+sum(a_j))!. A common denominator (d-1+sum(a_j))!
// makes every term of the derivative integral and its two facet integrals integral.

const factorials = [1n]

function factorial(n) {
  while (factorials.length <= n) {
    factorials.push(factorials.at(-1) * BigInt(factorials.length))
  }
  return factorials[n]
}

function total(values) {
  return values.reduce((sum, value) => sum + value, 0)
}

function productOfFactorials(values) {
  return values.reduce((product, value) => product * factorial(value), 1n)
}

// Iterating all arrays of length slots whose total is at most budget also
// handles the zero-dimensional facet: its unique exponent vector is empty.
function* exponentVectors(slots, budget, prefix = []) {
  if (slots === 0) {
    yield prefix
    return
  }
  for (let value = 0; value <= budget; value++) {
    yield* exponentVectors(slots - 1, budget - value, [...prefix, value])
  }
}

function scaledMoment(exponents, commonDenominator) {
  const denominator = factorial(exponents.length + total(exponents))
  if (commonDenominator % denominator !== 0n) {
    throw new Error('moment denominator did not divide the common denominator')
  }
  return productOfFactorials(exponents) * (commonDenominator / denominator)
}

function checkCoordinate(exponents, coordinate) {
  const dimension = exponents.length
  const power = exponents[coordinate]
  const rest = exponents.filter((_, index) => index !== coordinate)
  const commonDenominator = factorial(dimension - 1 + total(exponents))

  let derivative = 0n
  if (power > 0) {
    const differentiated = [...exponents]
    differentiated[coordinate]--
    derivative = BigInt(power) * scaledMoment(differentiated, commonDenominator)
  }

  // Lower face substitutes 0; upper face substitutes 1-sum(u), expanded
  // independently by the multinomial theorem before integrating each term.
  const lower = power === 0 ? scaledMoment(rest, commonDenominator) : 0n
  let upper = 0n
  for (const shift of exponentVectors(rest.length, power)) {
    const order = total(shift)
    const divisor = factorial(power - order) * productOfFactorials(shift)
    const coefficient = (order % 2 === 0 ? 1n : -1n) * factorial(power) / divisor
    const shifted = rest.map((value, index) => value + shift[index])
    upper += coefficient * scaledMoment(shifted, commonDenominator)
  }
  if (derivative !== upper - lower) {
    throw new Error('facet identity failed: ' + JSON.stringify({ exponents, coordinate }))
  }
}

const rows = []
for (let dimension = 1; dimension <= 6; dimension++) {
  let cases = 0
  let zero = 0
  for (const exponents of exponentVectors(dimension, 7)) {
    for (let coordinate = 0; coordinate < dimension; coordinate++) {
      checkCoordinate(exponents, coordinate)
      cases++
      if (exponents[coordinate] === 0) {
        zero++
      }
    }
  }
  rows.push({
    ambient_dimension: dimension,
    cases,
    identically_zero_derivative: zero
  })
}
console.log(JSON.stringify(rows, null, 2))
