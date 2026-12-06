function boundedPairCensus() {
  function requireTrue(proposition, message) {
    if (!proposition) throw new Error(message);
  }

  function simplexGeometry(n) {
    const pairs = new Map();
    const triples = [];
    const quartetMasks = [];
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) {
        pairs.set(a * n + b, pairs.size);
      }
    }
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) {
        for (let c = b + 1; c < n; c++) {
          triples.push({
            vertices: [a, b, c],
            pairs: [pairs.get(a * n + b), pairs.get(a * n + c), pairs.get(b * n + c)]
          });
        }
      }
    }
    for (let a = 0; a < n; a++) {
      for (let b = a + 1; b < n; b++) {
        for (let c = b + 1; c < n; c++) {
          for (let d = c + 1; d < n; d++) {
            const quartet = new Set([a, b, c, d]);
            let mask = 0;
            triples.forEach((triple, index) => {
              if (triple.vertices.every(vertex => quartet.has(vertex))) mask |= 1 << index;
            });
            quartetMasks.push(mask);
          }
        }
      }
    }
    return {pairCount: pairs.size, triples, quartetMasks};
  }

  function exhaustive(n) {
    const {pairCount, triples, quartetMasks} = simplexGeometry(n);
    const graphCount = 1 << triples.length;
    const population = new Uint8Array(graphCount);
    for (let mask = 1; mask < graphCount; mask++) {
      population[mask] = 1 + population[mask & (mask - 1)];
    }
    const degrees = new Uint8Array(pairCount);
    const cleanTargets = [];
    const distanceInputs = [];
    let edgeCoverChecks = 0;
    let lowerEqualities = 0;
    let previousMask = 0;
    for (let i = 0; i < graphCount; i++) {
      // Consecutive Gray-code masks differ in one triple, hence three pair degrees.
      const mask = i ^ (i >>> 1);
      if (i > 0) {
        const flip = mask ^ previousMask;
        const index = 31 - Math.clz32(flip);
        const increment = (mask & flip) ? 1 : -1;
        for (const pair of triples[index].pairs) degrees[pair] += increment;
      }
      previousMask = mask;
      const edges = population[mask];
      const delta = degrees.reduce((largest, value) => Math.max(largest, value), 0);
      let singleton = 0;
      let tetrahedra = 0;
      for (const quartet of quartetMasks) {
        const induced = population[quartet & mask];
        if (induced === 1) singleton++;
        if (induced === 4) tetrahedra++;
      }
      const squareSum = degrees.reduce((sum, degree) => sum + degree * degree, 0);
      requireTrue(singleton >= n * edges - squareSum, "singleton incidence lower bound");
      requireTrue(singleton >= (n - 3 * delta) * edges, "maximum pair-degree lower bound");
      if (singleton === (n - 3 * delta) * edges) lowerEqualities++;
      if (singleton === 0) {
        triples.forEach((triple, index) => {
          if ((mask & (1 << index)) === 0) return;
          const coverage = triple.pairs.reduce((sum, pair) => sum + degrees[pair], 0);
          requireTrue(coverage >= n, "each retained edge covers all vertices");
          edgeCoverChecks++;
        });
        if (tetrahedra === 0) cleanTargets.push(mask);
      }
      if (n <= 5 || n >= 6 * delta) distanceInputs.push({mask, delta, edges});
    }

    let comparisons = 0;
    let nonemptyTies = 0;
    for (const {mask, delta, edges} of distanceInputs) {
      for (const target of cleanTargets) {
        const common = population[mask & target];
        const inserted = population[target & ~mask];
        const distance = population[mask ^ target];
        requireTrue(n * common <= 3 * delta * (common + inserted), "retained-edge bound");
        if (n >= 6 * delta) {
          requireTrue(distance >= edges, "empty target is optimal");
          if (target !== 0 && distance === edges) {
            requireTrue(n === 6 * delta, "strict uniqueness");
            nonemptyTies++;
          }
        }
        comparisons++;
      }
    }
    return {
      n, graphs: graphCount, clean_targets: cleanTargets.length,
      singleton_bound_equalities: lowerEqualities, singleton_free_edge_checks: edgeCoverChecks,
      full_distance_comparisons: comparisons, nonempty_optimal_ties_in_guaranteed_range: nonemptyTies
    };
  }

  function parityExample(delta, balanced) {
    const parts = [[], [], []];
    const labels = [];
    for (let label = 0; label < 6; label++) {
      const size = balanced || label % 2 === 0 ? delta : delta - 1;
      for (let i = 0; i < size; i++) {
        parts[Math.floor(label / 2)].push(labels.length);
        labels.push(label);
      }
    }
    const degrees = new Map();
    function countPair(left, right) {
      const key = left * labels.length + right;
      degrees.set(key, 1 + (degrees.get(key) || 0));
    }
    let retained = 0;
    let total = 0;
    for (const a of parts[0]) {
      for (const b of parts[1]) {
        for (const c of parts[2]) {
          total++;
          if ((labels[a] + labels[b] + labels[c]) % 2 !== 0) continue;
          retained++;
          countPair(a, b);
          countPair(a, c);
          countPair(b, c);
        }
      }
    }
    const inserted = total - retained;
    requireTrue(Math.max(0, ...degrees.values()) === delta, "maximum pair-codegree of example");
    requireTrue(retained - inserted === (balanced ? 0 : 1), "parity construction costs");
    if (balanced) requireTrue(labels.length * retained === 3 * delta * total, "sharp incidence");
    return {delta, balanced, n: labels.length, original_edges: retained, complete_tripartite_edges: total, insertions: inserted};
  }

  return {
    finite: Array.from({length: 7}, (_, n) => exhaustive(n)),
    parity: [1, 2, 3, 4, 8, 16].flatMap(delta => [parityExample(delta, true), parityExample(delta, false)])
  };
}

console.log(JSON.stringify(boundedPairCensus(), null, 2));
