export default () => {
  function calculate(labels, cuts, options = {}) {
    const ordered = labels.slice().sort((a, b) => a - b);
    const count = labels.length;
    const aggregate = Array(count).fill(0);
    const numerator = Array(count).fill(0);
    const totals = Array(cuts.length).fill(0);
    const weights = Array(cuts.length).fill(0);
    let constant = 0;
    let denominator = 0;
    for (let iteration = 0; iteration < (options.iterations ?? 20000); iteration++) {
      let chosen = 0;
      for (let index = 1; index < cuts.length; index++) {
        if (totals[index] > totals[chosen]) chosen = index;
      }
      const cut = cuts[chosen];
      weights[chosen]++;
      constant += cut.constant;
      for (let slot = 0; slot < count; slot++) aggregate[slot] += cut.coefficients[slot];
      const order = Array.from({ length: count }, (_, slot) => slot)
        .sort((a, b) => aggregate[b] - aggregate[a] || a - b);
      const permutation = Array(count);
      let minimum = constant;
      for (let index = 0; index < count; index++) {
        permutation[order[index]] = ordered[index];
        minimum += aggregate[order[index]] * ordered[index];
      }
      if (minimum > 0) {
        return { status: "positive_integer_certificate", weights, constant, aggregate,
          minimum, minimizingPermutation: permutation, iterations: iteration + 1 };
      }
      for (let slot = 0; slot < count; slot++) numerator[slot] += permutation[slot];
      denominator++;
      let maximum = -Infinity;
      for (let index = 0; index < cuts.length; index++) {
        let value = cuts[index].constant;
        for (let slot = 0; slot < count; slot++) value += cuts[index].coefficients[slot] * permutation[slot];
        totals[index] += value;
        maximum = Math.max(maximum, totals[index]);
      }
      if (maximum <= 0) {
        return { status: "feasible_exact_average", numerator, denominator,
          maximumCutNumerator: maximum, iterations: iteration + 1 };
      }
    }
    return { status: "iteration_limit", weights, constant, aggregate, numerator, denominator,
      maximumCutNumerator: Math.max(...totals) };
  }
  return { calculate };
};
