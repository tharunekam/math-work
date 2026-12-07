export default () => {
  function evaluate(cuts, labels) {
    let energy = 0;
    let violated = 0;
    let maximum = -Infinity;
    for (const cut of cuts) {
      let value = cut.constant;
      let scale = 0;
      for (let index = 0; index < labels.length; index++) {
        value += cut.coefficients[index] * labels[index];
        scale += cut.coefficients[index] ** 2;
      }
      if (value > 0) {
        violated++;
        energy += value * value / Math.max(1, scale);
      }
      maximum = Math.max(maximum, value);
    }
    return { energy, violated, maximum };
  }

  function replay(original, cuts, maximumIterations = 10000, keep = 32) {
    const labels = original.slice().sort((left, right) => left - right);
    const count = labels.length;
    const totals = Array(cuts.length).fill(0);
    const aggregate = Array(count).fill(0);
    const numerator = Array(count).fill(0);
    const best = [];
    const retained = new Set();
    let iterations = 0;
    let maximum = Infinity;
    while (iterations < maximumIterations) {
      let chosen = 0;
      for (let index = 1; index < cuts.length; index++) {
        if (totals[index] > totals[chosen]) chosen = index;
      }
      for (let index = 0; index < count; index++) {
        aggregate[index] += cuts[chosen].coefficients[index];
      }
      const order = Array.from({ length: count }, (_, index) => index)
        .sort((left, right) => aggregate[right] - aggregate[left] || left - right);
      const permutation = Array(count);
      for (let index = 0; index < count; index++) {
        permutation[order[index]] = labels[index];
        numerator[order[index]] += labels[index];
      }
      maximum = -Infinity;
      for (let index = 0; index < cuts.length; index++) {
        let value = cuts[index].constant;
        for (let slot = 0; slot < count; slot++) {
          value += cuts[index].coefficients[slot] * permutation[slot];
        }
        totals[index] += value;
        maximum = Math.max(maximum, totals[index]);
      }
      iterations++;
      const score = evaluate(cuts, permutation);
      const key = permutation.join(",");
      if (!retained.has(key) && (best.length < keep || score.energy < best[best.length - 1].energy)) {
        retained.add(key);
        best.push({ iteration: iterations, ...score, labels: permutation });
        best.sort((left, right) => left.energy - right.energy || left.iteration - right.iteration);
        if (best.length > keep) retained.delete(best.pop().labels.join(","));
      }
      if (maximum <= 0) break;
    }
    return { denominator: iterations, numerator, maximumCutNumerator: maximum, best };
  }
  return { evaluate, replay };
};
