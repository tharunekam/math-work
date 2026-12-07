export function verifyAreaIdentity(model, side) {
  const coefficients = new Map();
  function add(first, second, coefficient) {
    if (first === model.lower || second === model.lower) return;
    const variables = [];
    for (const node of [first, second]) {
      if (node === model.upper) coefficient *= side;
      else variables.push(node);
    }
    const key = variables.sort((a, b) => a - b).join(",");
    coefficients.set(key, (coefficients.get(key) || 0) + coefficient);
  }
  for (const [left, right, bottom, top] of model.rectangles) {
    add(right, top, 1);
    add(right, bottom, -1);
    add(left, top, -1);
    add(left, bottom, 1);
  }
  const constant = coefficients.get("") || 0;
  const nonconstant = [...coefficients].filter(([key, value]) => key && value !== 0);
  if (constant !== side * side || nonconstant.length) throw new Error("area is not the board-area polynomial");
  return { rectangleCount: model.rectangles.length, coordinateCount: model.count - 2,
    distinctMonomials: coefficients.size, squareArea: constant };
}

export function replayIntegerFarkas(rows, bounds, certificate) {
  if (rows.length !== bounds.length || certificate.weights.length !== rows.length) {
    throw new Error("certificate row count");
  }
  const columns = Array(rows[0].length).fill(0n);
  let bound = 0n;
  let nonzero = 0;
  for (let i = 0; i < rows.length; i++) {
    const weight = BigInt(certificate.weights[i]);
    if (weight < 0n) throw new Error("negative Farkas multiplier");
    if (!weight) continue;
    nonzero++;
    bound += weight * BigInt(bounds[i]);
    for (let j = 0; j < columns.length; j++) columns[j] += weight * BigInt(rows[i][j]);
  }
  if (bound >= 0n || columns.some(value => value < 0n) || bound !== BigInt(certificate.bound) ||
      columns.some((value, column) => value !== BigInt(certificate.columnSums[column]))) {
    throw new Error("integer Farkas certificate fails");
  }
  return { bound: Number(bound), rowsWithNonzeroMultiplier: nonzero, columns: columns.length };
}
