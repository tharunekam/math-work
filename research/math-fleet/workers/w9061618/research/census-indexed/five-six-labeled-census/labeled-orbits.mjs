export function proveOrbitCounts(tables) {
  const check = (ok, why) => { if (!ok) throw new Error(why); };
  const factorial = [1];
  for (let i = 1; i <= 12; i++) factorial.push(i * factorial[i - 1]);
  const pop = Array.from({length: 4096}, (_, x) => {
    let n = 0; for (; x; x &= x - 1) n++; return n;
  });
  const permutations = new Map();
  function permutationTables(n) {
    if (permutations.has(n)) return permutations.get(n);
    const permutationsOfRows = [];
    const visit = (ordered, left) => {
      if (left.length === 0) {
        const transform = new Uint8Array(1 << n);
        for (let mask = 0; mask < transform.length; mask++) {
          for (let j = 0; j < n; j++) transform[mask] |= ((mask >>> ordered[j]) & 1) << j;
        }
        permutationsOfRows.push(transform);
        return;
      }
      for (const j of left) visit([...ordered, j], left.filter(k => k !== j));
    };
    visit([], Array.from({length: n}, (_, j) => j));
    check(permutationsOfRows.length === factorial[n], "incomplete row permutations");
    permutations.set(n, permutationsOfRows);
    return permutationsOfRows;
  }
  function canonical(rows) {
    const columns = Array.from({length: 12}, (_, v) =>
      rows.reduce((acc, mask, j) => acc | (((mask >>> v) & 1) << j), 0));
    const histogram = new Map();
    for (const c of columns) histogram.set(c, (histogram.get(c) || 0) + 1);
    let best, minimizers = 0;
    const sorted = new Uint8Array(12);
    for (const pi of permutationTables(rows.length)) {
      for (let i = 0; i < 12; i++) sorted[i] = pi[columns[i]];
      sorted.sort();
      const code = String.fromCharCode(...sorted);
      if (best === undefined || code < best) {best = code; minimizers = 1;}
      else if (code === best) minimizers++;
    }
    const stabilizer = [...histogram.values()].reduce((n, c) => n * factorial[c], minimizers);
    check(factorial[12] % stabilizer === 0, "stabilizer does not divide 12!");
    return {best, labeled: factorial[12] / stabilizer, automorphisms: stabilizer};
  }
  function stratum(sizes, support) {
    return [sizes.filter(s => s === 3).length, sizes.filter(s => s === 4).length,
            sizes.filter(s => s === 5).length, pop[support]].join(",");
  }
  function classify(rank, models) {
    const keys = new Set(), orbits = [], groups = new Map(), automorphismCounts = new Map();
    for (const rows of models) {
      check(rows.length === rank && new Set(rows).size === rank, "non-simple model");
      const {best, labeled, automorphisms} = canonical(rows);
      check(!keys.has(best), "two listed models are isomorphic");
      keys.add(best);
      orbits.push(labeled);
      automorphismCounts.set(automorphisms, (automorphismCounts.get(automorphisms) || 0) + 1);
      const sizes = rows.map(m => pop[m]), max = Math.max(...sizes);
      const key = stratum(sizes, rows.reduce((x, y) => x | y, 0));
      const g = groups.get(key) || {isomorphismClasses: 0, labeledFamilies: 0, markedLargestLines: 0};
      g.isomorphismClasses++;
      g.labeledFamilies += labeled;
      g.markedLargestLines += labeled * sizes.filter(s => s === max).length;
      groups.set(key, g);
    }
    return {orbits, groups, automorphismCounts};
  }
  const rankFour = tables[0].parents.map(([p]) => p);
  const levels = [rankFour, tables[0].models, tables[1].models];
  const classes = levels.map((models, i) => classify(i + 4, models));
  const result = [];
  for (let i = 0; i < 3; i++) {
    const level = classes[i];
    const groups = [...level.groups.entries()].sort(([a], [b]) => a.localeCompare(b, "en"));
    const stat = {rank: i + 4, isomorphismClasses: levels[i].length,
      labeledFamilies: groups.reduce((a, [, g]) => a + g.labeledFamilies, 0),
      rowPermutationsTested: levels[i].length * factorial[i + 4],
      automorphismGroupOrders: Object.fromEntries([...level.automorphismCounts.entries()].sort((a,b) => a[0]-b[0]))};
    if (i > 0) {
      const parentIncidences = new Map();
      for (let j = 0; j < levels[i - 1].length; j++) {
        const p = levels[i - 1][j];
        check(p.join(",") === tables[i - 1].parents[j][0].join(","), "different parent catalogue");
        const sizes = p.map(m => pop[m]);
        const oldSupport = p.reduce((x, y) => x | y, 0);
        const minimum = Math.max(3, ...sizes);
        const loss = sizes.reduce((a, s) => a + s * (s - 1) / 2 - 1, 0);
        const multiplicities = new Map();
        for (let mask = 0; mask < 4096; mask++) {
          const s = pop[mask];
          if (s < minimum || s > 5 || loss + s * (s - 1) / 2 - 1 > 23 ||
              p.some(m => pop[m & mask] > 1)) continue;
          const key = stratum([...sizes, s], oldSupport | mask);
          multiplicities.set(key, (multiplicities.get(key) || 0) + 1);
        }
        for (const [key, count] of multiplicities) {
          parentIncidences.set(key, (parentIncidences.get(key) || 0) + count * classes[i - 1].orbits[j]);
        }
      }
      check(parentIncidences.size === groups.length, "unexpected parent-extension stratum");
      for (const [key, g] of groups) {
        const parents = parentIncidences.get(key);
        check(Number.isSafeInteger(parents) && parents === g.markedLargestLines, "double count at " + key);
      }
      stat.markedLargestLineIncidences = groups.reduce((a, [,g]) => a + g.markedLargestLines, 0);
    }
    stat.byTripleQuadrupleQuintupleSupport = Object.fromEntries(groups);
    result.push(stat);
  }
  return result;
}
