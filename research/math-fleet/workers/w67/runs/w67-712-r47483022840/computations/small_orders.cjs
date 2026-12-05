// Run with Node.js. The search asks whether a fixed number of missing triples
// can meet every four-set. Each pruned node has a counting or a packing bound.

function subsets(n, k) {
  const result = [];
  function extend(prefix, next) {
    if (prefix.length === k) {
      result.push(prefix.slice());
      return;
    }
    for (let i = next; i <= n - (k - prefix.length); i++) {
      prefix.push(i);
      extend(prefix, i + 1);
      prefix.pop();
    }
  }
  extend([], 0);
  return result;
}

function findCover(n, budget) {
  const triples = subsets(n, 3);
  const quads = subsets(n, 4);
  const clauses = quads.map(q => triples.flatMap((e, i) =>
    e.every(vertex => q.includes(vertex)) ? [i] : []));
  const bit = i => 1n << BigInt(i);
  const all = size => (1n << BigInt(size)) - 1n;
  const quadBits = quads.map((_, i) => bit(i));
  const covers = triples.map((_, i) => clauses.reduce((mask, clause, j) =>
    clause.includes(i) ? mask | quadBits[j] : mask, 0n));
  let nodes = 0;

  function search(remaining, available, left, selected) {
    nodes++;
    if (remaining === 0n) return selected;
    if (left === 0) return null;
    const incidence = triples.map(() => 0);
    const live = [];
    for (let j = 0; j < clauses.length; j++) {
      if ((remaining & quadBits[j]) === 0n) continue;
      const options = clauses[j].filter(i => (available & bit(i)) !== 0n);
      if (options.length === 0) return null;
      for (const i of options) incidence[i]++;
      live.push({options, mask: options.reduce((m, i) => m | bit(i), 0n)});
    }
    // Even the sum of the best individual covering capacities must suffice.
    const capacities = incidence.slice().sort((a, b) => b - a);
    if (capacities.slice(0, left).reduce((a, b) => a + b, 0) < live.length) return null;
    const cost = row => row.options.reduce((s, i) => s + incidence[i], 0);
    live.sort((a, b) => a.options.length - b.options.length || cost(a) - cost(b));
    // Clauses whose option sets are disjoint need distinct missing triples.
    let used = 0n;
    let disjointCount = 0;
    for (const row of live) {
      if ((row.mask & used) !== 0n) continue;
      used |= row.mask;
      if (++disjointCount > left) return null;
    }
    // Every cover must take one option of the chosen unsatisfied clause.
    // Earlier options can be excluded in later siblings since those cases have run.
    let siblingOptions = available;
    for (const i of live[0].options.sort((a, b) => incidence[b] - incidence[a] || a - b)) {
      siblingOptions &= ~bit(i);
      const answer = search(remaining & ~covers[i], siblingOptions, left - 1, selected.concat(i));
      if (answer) return answer;
    }
    return null;
  }

  const answer = search(all(quads.length), all(triples.length), budget, []);
  const missing = answer === null ? null : answer.map(i => triples[i]);
  if (missing && (missing.length > budget ||
      !quads.every(q => missing.some(e => e.every(v => q.includes(v)))))) {
    throw Error("The witness failed independent quadruple coverage.");
  }
  return {n, budget, search_nodes: nodes, missing_triples: missing};
}

function cyclicFamily(n) {
  const color = i => i % 3;
  function triple([x, y, z]) {
    const [a, b, c] = [color(x), color(y), color(z)];
    return new Set([a, b, c]).size === 3 ||
      (a === b && c === (a + 1) % 3) ||
      (b === c && a === (b + 1) % 3) ||
      (c === a && b === (c + 1) % 3);
  }
  const edges = subsets(n, 3).filter(triple);
  const cliqueFree = subsets(n, 4).every(q =>
    [0, 1, 2, 3].some(i => !triple(q.filter((_, j) => j !== i))));
  if (!cliqueFree) throw Error("Four-set passed the cyclic edge rule.");
  return edges.length;
}

function verifyInstances() {
  const searches = [[6, 5], [6, 6], [7, 11], [7, 12]].map(([n, b]) => findCover(n, b));
  const known = new Map();
  for (const [failed, passed] of [[searches[0], searches[1]], [searches[2], searches[3]]]) {
    if (failed.missing_triples !== null || !passed.missing_triples ||
        passed.budget !== failed.budget + 1) throw Error("Unresolved finite optimum.");
    known.set(failed.n, subsets(failed.n, 3).length - passed.budget);
  }
  // Each edge survives exactly n-3 one-vertex deletions, giving the upper bound.
  const extensions = [];
  for (const n of [8, 9]) {
    const upper = Math.floor(n * known.get(n - 1) / (n - 3));
    const lower = cyclicFamily(n);
    if (upper !== lower) throw Error("Construction and deletion bound differ.");
    known.set(n, lower);
    extensions.push({n, cyclic_edges: lower, deletion_upper: upper});
  }
  return {status: "computational evidence", verification: "exact discrete search; Lean certification pending",
    searches, extensions, extremal_counts: Object.fromEntries(known)};
}

if (typeof module !== "undefined" && typeof require !== "undefined") {
  module.exports = {findCover, cyclicFamily, verifyInstances};
  if (require.main === module) console.log(JSON.stringify(verifyInstances(), null, 2));
}
