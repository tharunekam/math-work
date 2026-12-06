// Capacity witnesses for the degree-two, triangle-free direction construction.
export const targets = [296, 297];
export const cutoff = 15400;
export const baseOrder = 178;

export function triangular(order) {
  return order * (order - 1) / 2;
}

export function componentCapacity(order) {
  let best = 0;
  for (const prime of [5, 7, 11]) {
    const available = order - 2 * prime * prime;
    if (available < 0) continue;
    const full = Math.min(Math.floor(available / (2 * prime)), prime + 1);
    const remaining = available - 2 * prime * full;
    const partial = full < prime + 1 ? Math.min(remaining, 2 * prime - 1) : 0;
    best = Math.max(best, prime * prime * full + Math.floor(partial * partial / 4));
  }
  // A separate component may have one rectangular layer over the rationals.
  for (let left = 1; 2 * left * left + 2 * left <= order; left++) {
    for (let right = left; 2 * left * right + left + right <= order; right++) {
      best = Math.max(best, left * right);
    }
  }
  return best;
}

export function capacityTable(limit = 2 * baseOrder - 1) {
  const single = Array.from({length: limit + 1}, (_, order) => componentCapacity(order));
  return single.map((value, order) => {
    let best = value;
    for (let first = 1; first < order; first++) {
      best = Math.max(best, single[first] + single[order - first]);
    }
    return best;
  });
}

export function missingInternalTotals(capacities) {
  const attained = new Uint8Array(cutoff + 1);
  for (let order = 0; order <= 179; order++) {
    for (let cells = 0; cells <= capacities[order]; cells++) {
      const colors = triangular(order) - 2 * cells;
      if (colors >= 0 && colors <= cutoff) attained[colors] = 1;
    }
  }
  return Array.from(attained, (_, colors) => colors)
    .filter(colors => colors >= 296 && !attained[colors]);
}
