/** Exact doubled directions in the normalized diameter chart for 3-power rotations.
 * A folded exponent compares chord lengths on a root grid without evaluating sine.
 * Prime-to-three integrality separately eliminates every right-angle solution.
 */
export function cubicCharts(power) {
  const order = 2 * 3 ** power;
  function gcd(a, b) {
    while (b !== 0) [a, b] = [b, a % b];
    return a;
  }
  function folded(value) {
    const residue = (value % order + order) % order;
    return Math.min(residue, order - residue);
  }
  const units = Array.from({length: order}, (_, i) => i).filter(i => gcd(i, order) === 1);
  let pairs = 0;
  let right = 0;
  let comparisons = 0;
  const nonright = [];
  for (let a = 1; a < order; a++) {
    for (let b = 1; b < order; b++) {
      if (a === b) continue;
      pairs++;
      const c = b - a;
      let allowed = true;
      for (const u of units) {
        comparisons++;
        const cap = folded(c * u);
        if (folded(a * u) > cap || folded(b * u) > cap) {
          allowed = false;
          break;
        }
      }
      if (!allowed) continue;
      if (folded(c) === order / 2) {
        if (a === order / 2 || b === order / 2) throw Error('degenerate right chart');
        right++;
      } else {
        if ((6 * a) % order !== 0 || (6 * b) % order !== 0) throw Error('unexpected conductor');
        nonright.push([6 * a / order, 6 * b / order]);
      }
    }
  }
  if (right !== order - 2) throw Error('incomplete right-angle family');
  if (JSON.stringify(nonright) !== '[[1,5],[2,4],[4,2],[5,1]]') throw Error('unexpected nonright sites');
  return {power, rotation_group_order: order, nondegenerate_pairs: pairs,
    exact_chord_comparisons: comparisons, right_charts_before_integrality: right,
    surviving_modulo_six_pairs: nonright};
}

console.log(JSON.stringify(Array.from({length: 7}, (_, i) => cubicCharts(i+1)), null, 2));
