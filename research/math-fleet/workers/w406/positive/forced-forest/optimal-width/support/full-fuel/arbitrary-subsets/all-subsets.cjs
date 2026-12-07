// TheBarLab's recurrence, W43/W36's finite-43 root, and W114's arithmetic formulation.
"use strict";

const INITIAL = [13, 19, 31, 43];

function smallestPrimeFactors(limit) {
  const divisor = new Uint32Array(limit + 1);
  for (let prime = 2; prime * prime <= limit; prime++) {
    if (divisor[prime]) continue;
    for (let n = prime * prime; n <= limit; n += prime) {
      if (!divisor[n]) divisor[n] = prime;
    }
  }
  return divisor;
}

function predecessorRecipe(prime, divisor) {
  let n = prime + 1;
  let k = 0;
  let j = 0;
  while (n % 2 === 0) { n /= 2; k++; }
  while (n % 3 === 0) { n /= 3; j++; }
  if (j > 2) return null;
  const parents = [];
  while (n > 1) {
    const q = divisor[n] || n;
    n /= q;
    if (n % q === 0) return null;
    parents.push(q);
  }
  return {k, j, parents};
}

function jointTree(recipe, nodes) {
  let mask = 0n;
  let cost = recipe.j;
  let size = 1;
  for (const label of recipe.parents) {
    const parent = nodes.get(label);
    if (!parent || (mask & parent.mask) !== 0n) return null;
    mask |= parent.mask;
    cost += parent.cost;
    size += parent.size;
    if (cost > 2) return null;
  }
  return {...recipe, mask, cost, size};
}

function replay(ends, nodes, size) {
  const used = new Set();
  function collect(label) {
    const node = nodes.get(label);
    if (!node.size) return;
    if (used.has(label)) throw Error("Repeated ancestor " + label);
    used.add(label);
    node.parents.forEach(collect);
  }
  ends.forEach(collect);
  const word = [...used].sort((a, b) => a - b);
  if (word.length !== size) throw Error("Forest size mismatch");

  const support = new Set(INITIAL);
  const product = xs => [...xs].reduce((acc, p) => acc * BigInt(p), 1n);
  let threes = 2;
  let floor = 43;
  let scale = 2n ** 24n;
  const trace = [];
  for (const p of word) {
    const {k, j, parents} = nodes.get(p);
    if (p <= floor || threes < j || parents.some(q => !support.has(q))) {
      throw Error("Ineligible predecessor at " + p);
    }
    if (2n ** BigInt(k) * 3n ** BigInt(j) * product(parents) !== BigInt(p + 1)) {
      throw Error("Incorrect factorization at " + p);
    }
    threes -= j;
    scale *= 2n ** BigInt(k);
    parents.forEach(q => support.delete(q));
    support.add(p);
    floor = p;
    const twiceK = 6n * 3n ** BigInt(threes) * product(support);
    trace.push({p, k, j, used: parents, scale: String(scale), twiceK: String(twiceK), nonterminal: scale < twiceK});
  }
  return {word, trace};
}

function originPacking(cap) {
  const divisor = smallestPrimeFactors(cap + 1);
  const nodes = new Map();
  const origins = [];
  function originMask(p) {
    const mask = 1n << BigInt(origins.length);
    origins.push(p);
    return mask;
  }
  for (const p of INITIAL) nodes.set(p, {mask: originMask(p), cost: 0, size: 0});
  let best = {mask: 0n, cost: 0, size: 0, ends: [], horizon: 43};
  const table = new Map([[0n, best]]);
  const treeMaximum = new Map();
  const changes = [];
  for (let p = 47; p <= cap; p += 2) {
    if (divisor[p]) continue;
    const recipe = predecessorRecipe(p, divisor);
    if (!recipe) continue;
    const tree = jointTree(recipe, nodes);
    if (!tree) continue;
    if (tree.parents.length === 0) tree.mask = originMask(p);
    nodes.set(p, tree);

    const treeKey = tree.mask * 3n + BigInt(tree.cost);
    if ((treeMaximum.get(treeKey) ?? 0) >= tree.size) continue;
    treeMaximum.set(treeKey, tree.size);
    for (const prior of [...table.values()]) {
      const cost = prior.cost + tree.cost;
      if (cost > 2 || (prior.mask & tree.mask) !== 0n) continue;
      const mask = prior.mask | tree.mask;
      const size = prior.size + tree.size;
      const key = mask * 3n + BigInt(cost);
      if ((table.get(key)?.size ?? -1) >= size) continue;
      const ends = [...prior.ends, p];
      const next = {mask, cost, size, ends, horizon: p};
      table.set(key, next);
      if (size > best.size) {
        best = next;
        changes.push({horizon: p, depth: size, ends, cost});
      }
    }
  }
  return {cap, origins, reachable: nodes.size - INITIAL.length, nonDominated: treeMaximum.size,
          states: table.size, max: best.size, cost: best.cost, horizon: best.horizon,
          final: best.ends, ...replay(best.ends, nodes, best.size), changes};
}

module.exports = {originPacking};
if (require.main === module) {
  const limit = Number(process.argv[2] ?? 10000000);
  if (!Number.isSafeInteger(limit) || limit < 47 || limit > 20000000) {
    throw Error("Supply an integer ceiling from 47 through 20000000 for the dense sieve.");
  }
  process.stdout.write(JSON.stringify(originPacking(limit), null, 2) + "\n");
}
