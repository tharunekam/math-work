/** Enumerate every four-site subset of a square grid with integer arithmetic. */
function gridSpectrum(width) {
  const sites = Array.from({length: width * width}, (_, i) => [i % width, Math.floor(i / width)]);
  const squared = sites.map(([x,y]) => sites.map(([u,v]) => (x-u)**2 + (y-v)**2));
  const terminalCounts = {}, lengthCounts = {};
  let best = [0, 1], extremal = null, checked = 0, factorTwo = 0, sqrtThree = 0;

  function record(a,b,c,d) {
    const values = [...new Set([squared[a][b], squared[a][c], squared[a][d],
      squared[b][c], squared[b][d], squared[c][d]])].sort((u,v) => u-v);
    let numerator = values[1], denominator = values[0];
    for (let j = 2; j < values.length; j++) {
      if (values[j] * denominator < numerator * values[j-1]) {
        numerator = values[j];
        denominator = values[j-1];
      }
    }
    if (numerator * best[1] > best[0] * denominator) {
      best = [numerator, denominator];
      extremal = {sites: [a, b, c, d].map(i => sites[i]), squared_lengths: values};
    }
    if (numerator >= 4*denominator) factorTwo++;
    if (numerator > 3*denominator) sqrtThree++;
    const terminals = values.filter(v => !values.includes(4*v)).length;
    terminalCounts[terminals] = (terminalCounts[terminals] ?? 0) + 1;
    lengthCounts[values.length] = (lengthCounts[values.length] ?? 0) + 1;
    checked++;
  }

  for (let a = 0; a < sites.length; a++)
    for (let b = 0; b < a; b++)
      for (let c = 0; c < b; c++)
        for (let d = 0; d < c; d++)
          record(a,b,c,d);

  return {width, four_sets: checked, terminal_histogram: terminalCounts,
    lengths_histogram: lengthCounts, largest_min_consecutive_squared_ratio: best,
    extremal_configuration: extremal, factor_two_counterexamples: factorTwo,
    sqrt_three_counterexamples: sqrtThree};
}

const grids = [5, 7, 9].map(gridSpectrum);
if (grids.some(g => g.factor_two_counterexamples || g.terminal_histogram[1])) {
  throw new Error("Four-site counterexample");
}
console.log(JSON.stringify(grids, null, 2));
