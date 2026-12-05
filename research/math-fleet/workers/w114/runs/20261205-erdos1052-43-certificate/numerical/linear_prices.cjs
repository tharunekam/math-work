"use strict";

// Dual simplex tableau for the resource-price covering problem.
// For every prime q in [z,H], its consumption vector a must satisfy
// a·price ≥ ceil(2*scale/(q−1)). The objective counts three tokens c times
// and each factor once. Only the proposed integer prices leave this routine.
// Call the independent exact witness checker before accepting a row.
function proposePrices(state, cutoff, horizon, primeRows, scale = 2 ** 24) {
  const charge = q => Math.ceil((2 * scale) / (q - 1));
  const floorPrice = charge(horizon);
  const weights = [state.c, ...state.X.map(() => 1)];
  const constraints = [];
  for (const row of primeRows) {
    if (row.q < cutoff || row.q > horizon) continue;
    if (row.j === 0 && row.indices.length === 0) continue;
    const uses = [row.j, ...state.X.map((_, index) => Number(row.indices.includes(index)))];
    const remaining = charge(row.q) - floorPrice * (row.j + row.indices.length);
    if (remaining > 0) constraints.push({uses, remaining});
  }

  const n = weights.length;
  const m = constraints.length;
  const rhs = m + n;
  const tableau = Array.from({length: n + 1}, () => new Float64Array(rhs + 1));
  const basis = weights.map((_, i) => m + i);
  for (let i = 0; i < n; ++i) {
    for (let j = 0; j < m; ++j) tableau[i][j] = constraints[j].uses[i];
    tableau[i][m + i] = 1;
    tableau[i][rhs] = weights[i];
  }
  for (let j = 0; j < m; ++j) tableau[n][j] = -constraints[j].remaining;

  for (let iteration = 0; iteration < 10000; ++iteration) {
    const enter = tableau[n].subarray(0, rhs).findIndex(x => x < -1e-7);
    if (enter < 0) {
      const prices = weights.map((_, i) =>
        floorPrice + Math.max(0, Math.ceil(tableau[n][m + i] - 1e-7)));
      const exactCover = constraints.every(({uses, remaining}) =>
        uses.reduce((sum, a, i) => sum + a * (prices[i] - floorPrice), 0) >= remaining);
      return exactCover ? prices : null;
    }

    let leave = -1;
    let bestRatio = Infinity;
    for (let i = 0; i < n; ++i) {
      if (tableau[i][enter] <= 1e-10) continue;
      const ratio = tableau[i][rhs] / tableau[i][enter];
      if (ratio < bestRatio - 1e-9 ||
          (Math.abs(ratio - bestRatio) <= 1e-9 && (leave < 0 || basis[i] < basis[leave]))) {
        leave = i;
        bestRatio = ratio;
      }
    }
    if (leave < 0) return null;
    const pivot = tableau[leave][enter];
    for (let j = 0; j <= rhs; ++j) tableau[leave][j] /= pivot;
    for (let i = 0; i <= n; ++i) {
      if (i === leave || tableau[i][enter] === 0) continue;
      const factor = tableau[i][enter];
      for (let j = 0; j <= rhs; ++j) tableau[i][j] -= factor * tableau[leave][j];
    }
    basis[leave] = enter;
  }
  return null;
}

module.exports = {proposePrices};
