"use strict";

const {buildCatalog} = require("./ordinary-trees.js");

function invariant(condition, message) {
  if (!condition) throw new Error(message);
}
function powerMod(base, exponent, modulus) {
  let value = 1n;
  while (exponent) {
    if (exponent & 1n) value = value * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return value;
}
function makeCase(p, triple) {
  const P = BigInt(p), z = 2n ** P, y = 2n ** ((P + 1n) / 2n);
  const left = triple ? z*z + z + 1n - y*(z + 1n) : z - y + 1n;
  const rightNumerator = triple ? z*z + z + 1n + y*(z + 1n) : z + y + 1n;
  const denominator = triple ? 13n : 5n;
  invariant(rightNumerator % denominator === 0n, "normalization");
  const right = rightNumerator / denominator;
  const target = triple ? z**4n - z*z + 1n : z*z + 1n;
  invariant(left * right * denominator === target, "factorization");
  const cutoffExponent = (triple ? 2*p : p) + 1;
  const cutoff = 2n ** BigInt(cutoffExponent);
  invariant(1n < left && left < cutoff && 1n < right && right < cutoff, "size bounds");
  const fermat = [left, right].map(n => {
    const remainder = powerMod(3n, n - 1n, n);
    invariant(remainder !== 1n, "Fermat witness");
    return Number(remainder % 1000000007n);
  });
  const powers = new Map();
  const inverseSquare = powerMod(2809n, P - 2n, P);
  let residue = 1n, factor = 1n;
  for (let a = 0; a <= Math.floor(cutoffExponent / 10); a++) {
    invariant(!powers.has(Number(residue)), "unexpected repeated residue");
    powers.set(Number(residue), factor);
    residue = residue * inverseSquare % P;
    factor *= 2809n;
  }
  return {p, P, triple, left, right, cutoff, fermat, powers, matches: 0, tests: 0};
}

function verify() {
  const catalog = buildCatalog(5000000, 64, [[13, [13, 7]]]);
  const roots = [...catalog.nodes.keys()].sort((a, b) => a - b);
  const trees = roots.map(q => [...catalog.nodes.get(q)]);
  invariant(roots.length === 65, "ordinary root count");
  const cases = [makeCase(2657, false), makeCase(3761, false),
                 makeCase(2657, true), makeCase(3761, true)];
  let subsets = 0;
  function visit(start, product, used) {
    subsets++;
    for (const c of cases) {
      const power = c.powers.get(Number(product % c.P));
      if (power === undefined) continue;
      c.matches++;
      const q = 2n * product * power - 1n;
      if (q <= 5n || q > c.cutoff) continue;
      c.tests++;
      invariant(c.left % q !== 0n && c.right % q !== 0n, "candidate divisor " + q);
    }
    for (let i = start; i < roots.length; i++) {
      if (trees[i].some(r => used.has(r))) continue;
      for (const r of trees[i]) used.add(r);
      visit(i + 1, product * BigInt(roots[i]), used);
      for (const r of trees[i]) used.delete(r);
    }
  }
  visit(0, 1n, new Set());
  invariant(subsets === 1109520, "subset count");
  const expected = [
    [111165, 93207, 620150610, 629106241],
    [110904, 93813, 36910516, 498695025],
    [222047, 189958, 789747853, 683220241],
    [222025, 190825, 344197653, 331343388],
  ];
  const checks = cases.map((c, i) => {
    const row = [c.matches, c.tests, ...c.fermat];
    invariant(row.every((v, j) => v === expected[i][j]), "reproduction counts");
    return {p: c.p, index: c.triple ? 3*c.p : c.p, matches: c.matches,
            tests: c.tests, divisors: 0, fermat: c.fermat};
  });
  return {bound: 5000000, roots: roots.length, subsets, checks};
}

if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
