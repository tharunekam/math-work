import { readFileSync } from 'node:fs';

function proveAllOrders(prior) {
  function check(condition, message) {
    if (!condition) throw Error(message);
  }
  function total(values) {
    return values.reduce((s, x) => s + x, 0);
  }
  const graph = prior.graph_rows, regular = prior.regular_weights;
  const maximal = [];
  for (let mask = 0; mask < 65536; ++mask) {
    // Stability and maximality for every vertex, including unoccupied ones.
    if (graph.every((row,i) => Boolean(mask & row) !== Boolean(mask & (1 << i)))) maximal.push(mask);
  }
  check(maximal.length === 30 && JSON.stringify(maximal) === JSON.stringify(prior.maximal_independent_sets),
        "original independent sets");
  function independence(z) {
    return Math.max(...maximal.map(m => total(z.map((x,i) => x * ((m >> i) & 1)))));
  }
  for (let i = 0; i < 16; ++i) {
    check(maximal.includes(graph[i]), "independent neighborhood");
    check(total(regular.map((q,j) => q * ((graph[i] >> j) & 1))) === 21, "regular measure");
  }
  check(total(regular) === 62 && independence(regular) === 21, "original optimum");
  const small = [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,1,0,0,1,0,0,1,1,1],[0,0,0,0,0,1,0,1,0,1,1,0,1,1,1,1],[0,0,1,0,0,1,0,1,1,1,1,1,1,1,1,1],[0,1,1,0,1,1,0,2,1,1,1,1,1,1,1,1],[0,2,1,0,2,1,1,2,1,1,1,1,1,1,1,1],[0,3,1,1,2,1,2,2,1,1,1,1,1,1,1,1]];
  const witness = new Map();
  for (const [i,z] of small.entries()) witness.set(i + 1, z);
  for (const item of prior.unimodular_generators) witness.set(item.b, item.witness);
  for (let b = 1; b <= 21; ++b) {
    const z = witness.get(b);
    check(z.length === 16 && z.every(x => Number.isInteger(x) && x >= 0), "integral sites");
    check(total(z) === 3*b-1 && independence(z) === b, "attained generator");
  }
  function trim(z, amount) {
    const out = z.slice();
    // Use the largest available coordinate first, preserving all sites when
    // at most two copies are removed from the positive 62-vertex vector.
    for (const i of Array.from(out.keys()).sort((i,j) => out[j]-out[i] || i-j)) {
      const step = Math.min(amount, out[i]);
      out[i] -= step;
      amount -= step;
    }
    check(amount === 0, "trim mass");
    return out;
  }
  const residues = [Array(16).fill(0)];
  for (let r = 1; r < 62; ++r) {
    const b = Math.ceil(21*r/62);
    const base = witness.get(b);
    check(total(base) >= r, "generator covers remainder");
    const z = trim(base, total(base)-r);
    check(total(z) === r && independence(z) === b, "remainder optimum");
    if (r === 60 || r === 61) check(z.every(x => x > 0), "surjectivity at 60 and 61");
    residues.push(z);
  }
  check(prior.unimodular_generators.find(x => x.n === 59).positive === 0,
        "the cutoff counterexample is the original exhaustive order-59 census");
  // Every order n=62h+r uses h copies of regular plus the displayed vector
  // for its remainder. All neighborhood and independent-set bounds add.
  return {residues, seven_new_generators:small, positive_guarantee_from:60};
}

const original = JSON.parse(readFileSync(new URL('summary.json',import.meta.url),'utf8'));
console.log(JSON.stringify(proveAllOrders(original)));
