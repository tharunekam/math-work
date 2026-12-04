"use strict";

/*
 * Independent finite diagnostic for the product-distance palette inequality.
 * Run: node audit/check_palette.js
 * No packages, random choices, or network access are used.
 *
 * For every ordered pair of nonempty subsets A,B of F_p^2 (p=2 and p=3),
 * let D = {(x-u)(y-v) : (x,y) in A, (u,v) in B}.
 * Check |D| < p implies |A|+|B| <= p(|D|+1).
 *
 * This is finite testing, not a Lean checker receipt or a proof for all primes.
 * A and B are permitted to overlap, as in the mathematical lemma.
 */

function bitCount(mask) {
  let count = 0;
  while (mask !== 0) {
    mask &= mask - 1;
    count += 1;
  }
  return count;
}

function mod(value, p) {
  return ((value % p) + p) % p;
}

function points(mask, p) {
  const result = [];
  for (let index = 0; index < p * p; index += 1) {
    if ((mask & (1 << index)) !== 0) {
      result.push([index % p, Math.floor(index / p)]);
    }
  }
  return result;
}

function distanceMask(A, B, p) {
  let result = 0;
  const full = (1 << p) - 1;
  for (const [x, y] of A) {
    for (const [u, v] of B) {
      result |= 1 << mod((x - u) * (y - v), p);
      if (result === full) return result;
    }
  }
  return result;
}

function distanceValues(mask, p) {
  const result = [];
  for (let d = 0; d < p; d += 1) {
    if ((mask & (1 << d)) !== 0) result.push(d);
  }
  return result;
}

function exhaustive(p) {
  if (p !== 2 && p !== 3) throw new Error("This diagnostic is scoped to p=2,3.");
  const limit = 1 << (p * p);
  const subsets = Array.from({ length: limit }, (_, mask) => points(mask, p));
  const report = {
    p,
    orderedNonemptyPairs: 0,
    pairsWithProperPalette: 0,
    properPalettePairsWithBothSizesGreaterThanP: 0,
    properPalettePairsWithBothSizesGreaterThanPAndDisjoint: 0,
    violations: 0,
    firstViolation: null
  };
  for (let am = 1; am < limit; am += 1) {
    const A = subsets[am];
    for (let bm = 1; bm < limit; bm += 1) {
      const B = subsets[bm];
      report.orderedNonemptyPairs += 1;
      const dm = distanceMask(A, B, p);
      const k = bitCount(dm);
      if (k === p) continue;
      report.pairsWithProperPalette += 1;
      if (A.length > p && B.length > p) {
        report.properPalettePairsWithBothSizesGreaterThanP += 1;
        if ((am & bm) === 0) {
          report.properPalettePairsWithBothSizesGreaterThanPAndDisjoint += 1;
        }
      }
      if (A.length + B.length > p * (k + 1)) {
        report.violations += 1;
        if (report.firstViolation === null) {
          report.firstViolation = { A, B, D: distanceValues(dm, p) };
        }
      }
    }
  }
  return report;
}

const examples = {
  balancedP3: {
    p: 3,
    A: [[0, 0], [2, 0], [1, 1], [0, 2]],
    B: [[0, 0], [1, 0], [0, 1], [2, 2]]
  },
  equalityP3UnequalSizes: {
    p: 3,
    A: [[0, 0], [1, 1], [2, 2]],
    B: [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]
  }
};
for (const example of Object.values(examples)) {
  example.D = distanceValues(distanceMask(example.A, example.B, example.p), example.p);
  example.k = example.D.length;
  example.cardinalitySum = example.A.length + example.B.length;
  example.upperBound = example.p * (example.k + 1);
}
if (examples.balancedP3.D.join(",") !== "0,1") {
  throw new Error("Balanced diagnostic example did not reproduce.");
}
if (examples.equalityP3UnequalSizes.D.join(",") !== "0,2") {
  throw new Error("Unequal-size equality example did not reproduce.");
}

const report = {
  statement: "For nonempty A,B subset F_p^2, k=|{(x-u)(y-v)}|<p implies |A|+|B|<=p(k+1).",
  scope: "Exhaustive finite diagnostic for p=2 and p=3; no general theorem or Lean compilation is inferred from these tests.",
  exhaustive: [exhaustive(2), exhaustive(3)],
  examples
};
console.log(JSON.stringify(report, null, 2));
if (report.exhaustive.some(entry => entry.violations !== 0)) {
  throw new Error("A counterexample was found.");
}
