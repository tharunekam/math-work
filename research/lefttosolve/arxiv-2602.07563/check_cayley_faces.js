// Exact checks of the all-rank Cayley boundary formulas.
// Run with node check_cayley_faces.js. All polynomial arithmetic uses BigInt.

function invariant(condition, message) {
  if (!condition) throw new Error(message);
}

function integralQuotient(numerator, denominator) {
  invariant(numerator % denominator === 0n, "Nonintegral quotient");
  return numerator / denominator;
}

// Scale all pivots as in finite-ranks/finite_rank.cpp. Each live predecessor
// has the same accumulated denominator before the current cell is processed.
function triangularNumerator(rank, rows, cols, argument) {
  const k = BigInt(rank), m = BigInt(rows), n = BigInt(cols), u = BigInt(argument);
  let previous = Array(rank + 1).fill(0n);
  let current = Array(rank + 1).fill(0n);
  let diagonalProduct = 1n;
  previous[0] = 1n;
  for (let i = 1; i <= rank; i++) {
    const h = n - k + BigInt(i);
    diagonalProduct *= h;
    for (let j = 0; j <= i; j++) {
      let value, pivot;
      if (j === i) {
        value = m * n * u * current[j - 1] + k * h * previous[j - 1];
        pivot = k * h;
      } else {
        const width = m - BigInt(j);
        const population = BigInt(i - j);
        value = k * h * previous[j];
        if (j > 0) {
          value += width * (population + 1n) * m * n * u * current[j - 1];
          value += k * width * h * previous[j - 1];
        }
        pivot = k * width * h - population * m * n * u;
      }
      if (j > 0) previous[j - 1] = 0n;
      for (let a = j; a < i; a++) previous[a] *= pivot;
      for (let a = 0; a < j; a++) current[a] *= pivot;
      current[j] = value;
    }
    [previous, current] = [current, previous];
  }
  return integralQuotient(previous[rank], k ** (2n * k) * diagonalProduct * (m * n) ** k);
}

// A branch replaces the unvisited pivot with its cleared jump weight. When
// no particles remain, the next stage starts without any positive holding.
function pathNumerator(rank, rows, cols, argument) {
  const k = BigInt(rank), m = BigInt(rows), n = BigInt(cols), u = BigInt(argument);
  const factors = [];
  for (let i = 1; i <= rank; i++) {
    for (let j = 0; j < i; j++) {
      factors.push(k * (m - BigInt(j)) * (n - k + BigInt(i)) - m * n * BigInt(i - j) * u);
    }
  }
  let total = 0n, histories = 0;
  function visit(i, j) {
    if (i > rank) {
      total += factors.reduce((product, factor) => product * factor, 1n);
      histories++;
      return;
    }
    if (i === j) {
      visit(i + 1, j);
      return;
    }
    const slot = i * (i - 1) / 2 + j;
    const pivot = factors[slot];
    const h = n - k + BigInt(i);
    factors[slot] = k * h * (m - BigInt(i));
    visit(i + 1, j);
    factors[slot] = k * h * BigInt(i - j);
    visit(i, j + 1);
    factors[slot] = pivot;
  }
  visit(1, 0);
  return { value: integralQuotient(total, (k * m * n) ** k), histories };
}

function leadingRowTerm(rank, cols, argument) {
  const k = BigInt(rank), n = BigInt(cols), u = BigInt(argument);
  let product = 1n;
  for (let i = 1; i < rank; i++) product *= n - k + BigInt(i);
  for (let j = 1; j < rank; j++) product *= k - (k - BigInt(j)) * u;
  for (let i = 2; i < rank; i++) {
    for (let j = 1; j < i; j++) {
      product *= k * (n - k + BigInt(i)) - n * BigInt(i - j) * u;
    }
  }
  return product;
}

function endpoint(rank, rows, cols) {
  const k = BigInt(rank), m = BigInt(rows), n = BigInt(cols);
  let product = 1n;
  for (let i = 1; i < rank; i++) {
    product *= BigInt(i) * (m - BigInt(i)) * (n - k + BigInt(i));
    for (let j = 1; j < i; j++) {
      product *= k * (m - BigInt(j)) * (n - k + BigInt(i)) - m * n * BigInt(i - j);
    }
  }
  return product;
}

function runChecks() {
  const counts = { path_comparisons: 0, histories: 0, leading_differences: 0, endpoint_values: 0 };
  for (let rank = 2; rank <= 7; rank++) {
    const degree = rank * (rank - 1) / 2;
    let factorial = 1n;
    for (let i = 2; i <= degree; i++) factorial *= BigInt(i);
    for (const surplus of [0, 1, 4]) {
      const cols = rank + surplus;
      for (const argument of [-2, -1, 0, 1, 2]) {
        let differences = [];
        for (let rows = rank; rows <= rank + degree + 1; rows++) {
          const value = triangularNumerator(rank, rows, cols, argument);
          differences.push(value);
          if (argument === 1) {
            invariant(value === endpoint(rank, rows, cols), "Wrong endpoint product");
            counts.endpoint_values++;
          }
          if (rows <= rank + 1) {
            const path = pathNumerator(rank, rows, cols, argument);
            invariant(value === path.value, "Path and triangle disagree");
            counts.path_comparisons++;
            counts.histories += path.histories;
          }
        }
        while (differences.length > 2) {
          differences = differences.slice(1).map((next, index) => next - differences[index]);
        }
        const expected = factorial * leadingRowTerm(rank, cols, argument);
        invariant(differences.every(value => value === expected), "Wrong highest row-surplus coefficient");
        counts.leading_differences++;
      }
    }
  }
  return counts;
}

console.log(JSON.stringify(runChecks(), null, 2));
