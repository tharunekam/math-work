// Layer budgets for the one-copy affine construction.
export const cutoff = 8001;
export const targets = [294, 295];

export function triangular(order) {
  return order * (order - 1) / 2;
}

export function singleCopyCapacity(order) {
  let best = 0;
  for (const prime of [5, 7]) {
    const extra = order - 2 * prime * prime;
    if (extra < 0) continue;
    const permitted = prime * (prime + 1) / 2;
    const full = Math.min(Math.floor(extra / (2 * prime)), permitted);
    const left = extra - 2 * prime * full;
    const partial = full < permitted ? Math.min(left, 2 * prime - 1) : 0;
    best = Math.max(best, prime * prime * full + Math.floor(partial * partial / 4));
  }
  // A single rectangular layer over the rationals, with isolated padding.
  for (let a = 1; 2 * a * a + 2 * a <= order; a++) {
    for (let b = a; 2 * a * b + a + b <= order; b++) {
      best = Math.max(best, a * b);
    }
  }
  return best;
}

// Dynamic programming keeps exactly the exceptional layers permitted by the
// finite geometry checks. Unused anchors can be added as isolated padding.
export function maximumCells(labels, budget) {
  const rectangleLimit = labels === 4 ? 1 : labels === 5 ? 2 : 0;
  const sixLimit = labels === 6 ? 1 : 0;
  const stride = sixLimit + 1;
  const width = (rectangleLimit + 1) * stride;
  const best = new Int16Array((budget + 1) * width).fill(-1);
  const index = (used, rectangles, sixGrids) =>
    used * width + rectangles * stride + sixGrids;
  best[0] = 0;

  for (let used = 0; used <= budget; used++) {
    for (let rectangles = 0; rectangles <= rectangleLimit; rectangles++) {
      for (let sixGrids = 0; sixGrids <= sixLimit; sixGrids++) {
        const value = best[index(used, rectangles, sixGrids)];
        if (value < 0) continue;
        if (used < budget) {
          const padded = index(used + 1, rectangles, sixGrids);
          best[padded] = Math.max(best[padded], value);
        }
        for (let left = 1; left <= budget - used; left++) {
          for (let right = 1; left + right <= budget - used; right++) {
            for (let cells = 1; cells <= Math.min(labels, left * right); cells++) {
              const rectangle = (labels === 4 || labels === 5) &&
                left === 2 && right === 2 && cells === 4 ? 1 : 0;
              const sixGrid = labels === 6 && left + right === 5 && cells === 6 ? 1 : 0;
              if (rectangles + rectangle > rectangleLimit || sixGrids + sixGrid > sixLimit) {
                continue;
              }
              const next = index(used + left + right, rectangles + rectangle, sixGrids + sixGrid);
              best[next] = Math.max(best[next], value + cells);
            }
          }
        }
      }
    }
  }
  return Math.max(...best.slice(budget * width));
}

export function missingInternalTotals() {
  const attained = new Uint8Array(cutoff + 1);
  for (let order = 0; order <= 128; order++) {
    for (let cells = 0; cells <= singleCopyCapacity(order); cells++) {
      const colors = triangular(order) - 2 * cells;
      if (colors >= 0 && colors <= cutoff) attained[colors] = 1;
    }
  }
  return Array.from(attained, (_, colors) => colors)
    .filter(colors => colors >= 294 && !attained[colors]);
}
