"use strict";

const {generateForest} = require("./sharp-full-depth.cjs");
const registered = require("./registered-four-children.json");

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function reduced(a, b) {
  const common = gcd(a, b);
  return [a / common, b / common];
}

function cheapestAtEachLength(graph, root, cap) {
  const origin = [];
  const known = new Map();
  const byMaskAndLength = new Map();
  const cheaper = (a, b) => a.num * b.den < b.num * a.den;
  const initial = new Set(root.X);
  const newOrigin = p => {
    if (origin.length >= 30) throw Error("Too many support origins");
    origin.push(p);
    return 2 ** (origin.length - 1);
  };
  for (const q of root.X) {
    known.set(q, {mask: newOrigin(q), n: 0, num: 1n, den: 1n, parents: []});
  }
  for (const [p, row] of graph.nodes) {
    if (p > cap) break;
    if (p <= root.b || row.j !== 0) continue;
    let mask = 0, n = 1, num = BigInt(p + 1), den = BigInt(p), allowed = true;
    for (const q of row.parents) {
      const child = known.get(q);
      if (!child || (mask & child.mask)) {
        allowed = false;
        break;
      }
      mask |= child.mask;
      n += child.n;
      num *= child.num;
      den *= child.den;
    }
    if (!allowed) continue;
    if (!row.parents.length) mask = newOrigin(p);
    [num, den] = reduced(num, den);
    const option = {p, mask, n, num, den, parents: row.parents, k: row.k};
    known.set(p, option);
    const key = mask + "/" + n;
    const saved = byMaskAndLength.get(key);
    if (!saved || cheaper(option, saved)) byMaskAndLength.set(key, option);
  }
  const groups = Array.from({length: origin.length}, () => []);
  for (const option of byMaskAndLength.values()) {
    for (let i = 0; i < origin.length; i++) {
      if (option.mask & (2 ** i)) groups[i].push(option);
    }
  }
  const memo = new Map();
  function solve(mask) {
    if (memo.has(mask)) return memo.get(mask);
    if (mask === 0) return [{num: 1n, den: 1n, ends: []}];
    const bit = mask & -mask, index = 31 - Math.clz32(bit);
    // A forest either leaves this origin unused, or has exactly one final
    // tree consuming it. Choices for the disjoint remaining origins are free.
    const best = solve(mask ^ bit).slice();
    for (const t of groups[index]) {
      if ((t.mask & mask) !== t.mask) continue;
      const rest = solve(mask ^ t.mask);
      for (let i = 0; i < rest.length; i++) {
        if (!rest[i]) continue;
        const n = t.n + i, num = t.num * rest[i].num, den = t.den * rest[i].den;
        if (best[n] && best[n].num * den <= num * best[n].den) continue;
        best[n] = {num, den, ends: [...rest[i].ends, t.p]};
      }
    }
    memo.set(mask, best);
    return best;
  }
  const best = solve(2 ** origin.length - 1);
  const startScale = 2n ** BigInt(root.exponent);
  const startWeight = 6n * root.X.reduce((a, q) => a * BigInt(q), 1n);
  const minima = best.map((q, length) => {
    if (!q) throw Error("Missing prefix length " + length);
    const [num, den] = reduced(q.num, q.den);
    const live = startScale * num < startWeight * den;
    const history = new Set();
    function collect(p) {
      if (initial.has(p)) return;
      if (history.has(p)) throw Error("Repeated prime in reconstructed forest");
      history.add(p);
      known.get(p).parents.forEach(collect);
    }
    q.ends.forEach(collect);
    const word = [...history].sort((a, b) => a - b);
    if (word.length !== length) throw Error("Invalid history length");
    let D = startScale, crossed = false;
    const support = new Set(root.X);
    for (const p of word) {
      const row = known.get(p);
      const factors = row.parents.reduce((a, r) => a * BigInt(r), 1n);
      if (2n ** BigInt(row.k) * factors !== BigInt(p + 1)) throw Error("Invalid factorization");
      for (const r of row.parents) if (!support.delete(r)) throw Error("Unavailable factor");
      support.add(p);
      D *= 2n ** BigInt(row.k);
      const twiceK = 6n * [...support].reduce((a, r) => a * BigInt(r), 1n);
      if (D >= twiceK) crossed = true;
      else if (crossed) throw Error("Terminal threshold regressed");
    }
    const weight = 6n * [...support].reduce((a, r) => a * BigInt(r), 1n);
    if (D * startWeight * den !== weight * startScale * num || live === crossed) {
      throw Error("Euler product did not replay");
    }
    return {length, num: String(num), den: String(den), live, word};
  });
  if (minima.some((q, n) => n > 0 && q.live && !minima[n-1].live)) throw Error("Missing live prefix");
  return {root, primeCeiling: cap, reachable: known.size - initial.size, origins: origin,
    supportAndLengthClasses: byMaskAndLength.size, numberOfSubproblems: memo.size,
    arithmeticMaximum: best.length - 1, nonterminalMaximum: minima.filter(q => q.live).length - 1, minima};
}

if (require.main === module) {
  const cap = Number(process.argv[2] || 4115825761);
  if (!Number.isSafeInteger(cap) || cap < 383 || cap >= 2 ** 32) throw Error("Invalid ceiling");
  const graph = generateForest(cap);
  const results = registered.map(r => cheapestAtEachLength(graph, r.root, cap));
  process.stdout.write(JSON.stringify(results, null, 2) + "\n");
}
module.exports = {cheapestAtEachLength};
