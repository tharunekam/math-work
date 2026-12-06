/** Reduce the integer weights of an already verified 90-site cover. */
function reduceLeaf(rows, leaf, selected, rejected) {
  const originalDenominator = leaf[1];
  const original = leaf[0] === "l" ? leaf[2].map(i => [i, 1]) : leaf[2];
  const yes = new Uint8Array(90);
  const no = new Uint8Array(90);
  for (const site of selected) yes[site] = 1;
  for (const site of rejected) no[site] = 1;

  function margin(denominator, weights) {
    const coefficients = new Float64Array(90);
    let cost = 0;
    for (const [index, weight] of weights) {
      if (!weight) continue;
      const row = rows[index];
      cost += row.capacity * weight;
      for (const point of row.points) coefficients[point] += weight;
    }
    let value = 41 * denominator - cost;
    for (let point = 0; point < 90; point++) {
      if (yes[point]) value += Math.max(0, coefficients[point] - denominator);
      if (!no[point]) value -= Math.max(0, denominator - coefficients[point]);
    }
    if (!Number.isSafeInteger(value)) throw Error("inexact integer margin");
    return value;
  }

  if (margin(originalDenominator, original) <= 0) throw Error("invalid source certificate");
  let denominator = originalDenominator;
  let weights = original.map(pair => pair.slice());
  scale: for (let d = 1; d < originalDenominator && d <= 192; d++) {
    for (const round of [Math.round, Math.floor, Math.ceil]) {
      const proposal = original.map(([i, k]) => [i, round(k * d / originalDenominator)])
                               .filter(([, k]) => k > 0);
      if (margin(d, proposal) > 0) {
        denominator = d;
        weights = proposal;
        break scale;
      }
    }
  }

  // With the other rows held fixed, the strict superlevel set of the
  // concave dual margin is an interval. The original endpoint is feasible.
  let dropped;
  do {
    for (const pair of weights) {
      let lo = 0, hi = pair[1];
      while (lo < hi) {
        const mid = Math.floor((lo + hi) / 2);
        pair[1] = mid;
        if (margin(denominator, weights) > 0) hi = mid;
        else lo = mid + 1;
      }
      pair[1] = lo;
    }
    const count = weights.length;
    weights = weights.filter(([, k]) => k > 0);
    dropped = weights.length < count;
  } while (dropped);
  if (margin(denominator, weights) <= 0) throw Error("reduced inequality is not strict");
  if (denominator <= 1 && weights.every(([, k]) => k === 1)) {
    return ["l", denominator, weights.map(([i]) => i)];
  }
  return ["r", denominator, weights];
}

export function reduceCertificate(rows, mask, tree) {
  const yes = [], no = [];
  for (let site = 0; site < 45; site++) {
    (Math.floor(mask / 2 ** site) % 2 ? yes : no).push(site);
  }
  function recurse(t, on, off) {
    if (t[0] !== "s") return reduceLeaf(rows, t, on, off);
    const site = 45 + t[1];
    return ["s", t[1], recurse(t[2], [...on, site], off), recurse(t[3], on, [...off, site])];
  }
  return recurse(tree, yes, no);
}
