function verifySingleResidueObstruction() {
  const limit = 18;
  const points = [];
  const sums = new Set();
  let sidonSets = 0, fiberCases = 0, domains = 0, maximumCardinality = 0;
  function audit() {
    sidonSets++;
    maximumCardinality = Math.max(maximumCardinality, points.length);
    const top = points.at(-1) ?? 0;
    for (let p = 1; p <= 31; p++) {
      const counts = Array(p).fill(0);
      for (const x of points) counts[x % p]++;
      for (let m = 1; m <= 5; m++) {
        if (top > p * m * m) continue;
        domains += p;
        for (const count of counts) {
          if (points.length - count > m) continue;
          if (count * count > 4 * m * m + 2 || points.length > 3 * m) {
            throw Error('the single-fiber bound failed');
          }
          if (points.length > 0) {
            const c = Math.ceil(p * m * m / points.length ** 4);
            if (p > 81 * c * m * m) throw Error('quartic obstruction failed');
          }
          fiberCases++;
        }
      }
    }
  }
  function visit(start) {
    audit();
    for (let x = start; x <= limit; x++) {
      const newSums = [...points.map(y => x + y), 2 * x];
      if (newSums.some(value => sums.has(value))) continue;
      for (const value of newSums) sums.add(value);
      points.push(x);
      visit(x + 1);
      points.pop();
      for (const value of newSums) sums.delete(value);
    }
  }
  visit(0);
  return {ground: [0, limit], moduli: [1,31], exceptional_budget: [1,5],
    sidon_sets: sidonSets, maximum_cardinality: maximumCardinality,
    bounded_set_modulus_residue_budget_cases: domains, admissible_fiber_cases: fiberCases};
}
console.log(JSON.stringify(verifySingleResidueObstruction(), null, 2));
