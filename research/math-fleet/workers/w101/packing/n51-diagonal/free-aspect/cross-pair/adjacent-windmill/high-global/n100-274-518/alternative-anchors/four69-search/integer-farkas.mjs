export const integerFarkas = (coefficients, bounds, dual, upperRows) => {
  const count = coefficients[0]?.length ?? 0;
  if (upperRows.length !== count || coefficients.length !== bounds.length || dual.length !== bounds.length) {
    throw new Error("certificate dimension mismatch");
  }
  for (let column = 0; column < count; column++) {
    const row = coefficients[upperRows[column]];
    if (!row || row.some((value, index) => value !== Number(index === column))) {
      throw new Error("repair row is not a coordinate upper bound");
    }
  }
  if (coefficients.some(row => row.some(value => !Number.isSafeInteger(value))) ||
      bounds.some(value => !Number.isSafeInteger(value))) throw new Error("noninteger source");
  for (const scale of [10000, 1000000, 100000000, 10000000000]) {
    const weights = dual.map(value => Math.round(Math.max(0, value) * scale));
    if (weights.some(value => !Number.isSafeInteger(value))) continue;
    const columnSums = Array(count).fill(0);
    for (let row = 0; row < coefficients.length; row++) {
      for (let column = 0; column < count; column++) {
        columnSums[column] += weights[row] * coefficients[row][column];
      }
    }
    for (let column = 0; column < count; column++) {
      if (columnSums[column] < 0) {
        weights[upperRows[column]] -= columnSums[column];
        columnSums[column] = 0;
      }
    }
    const bound = bounds.reduce((sum, value, row) => sum + value * weights[row], 0);
    if (!Number.isSafeInteger(bound) || bound >= 0 || columnSums.some(value => !Number.isSafeInteger(value))) continue;
    const replay = Array(count).fill(0);
    for (let row = 0; row < coefficients.length; row++) {
      if (!Number.isSafeInteger(weights[row]) || weights[row] < 0) throw new Error("invalid integer multiplier");
      for (let column = 0; column < count; column++) replay[column] += weights[row] * coefficients[row][column];
    }
    if (replay.some(value => !Number.isSafeInteger(value) || value < 0)) throw new Error("certificate replay failed");
    return { weights, columnSums: replay, bound, scale };
  }
  return null;
};
