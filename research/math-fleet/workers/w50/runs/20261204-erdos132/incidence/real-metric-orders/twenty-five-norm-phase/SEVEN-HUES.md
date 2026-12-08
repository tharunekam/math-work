# Excluding seven new lengths just above old diameter pairs in F₂₅

Under the five-adic and equilateral-free hypotheses in README.md, a first non-diameter grade immediately above a diameter-only deepest grade requires at least **eight** abundant physical lengths. The field application includes the usual embedding of Q(√−2,√−7). Together with the deepest-grade result, every first grade carrying a non-diameter distance uses all four nonzero field norms and at least eight physical lengths. Where it lies immediately above the old diameter grade those eight are all abundant.

Suppose that grade has just seven new hues. In at least one of the four residue norms all the measured edges have the same exact physical length. Scale every digit by a nonzero residue field element so this norm is one. The finite field norm map surjects onto F₅×. A physical equilateral triangle is impossible, so the occupied digits contain no triangle of norm one. By README.md a rich tile can be thinned to c distinct digits with t=16−c doubled digits, 9≤c≤13. Choosing one representative site in each digit identifies its position in F₂₅. For a double write its second site as its first site plus a small physical displacement of length D. All these axes have the same length in the plane.

## Projecting signed displacements

Normalize the physical coordinates by a common displacement of the new grade. The small diameter displacements have strictly positive valuation. Choose a real scalar a of that valuation. It exists at any such stable place: start with a small nonzero displacement w, and put a=uw+conj(uw), choosing the unit u to avoid cancellation. The leading coefficient after division by w is z+cz⁵, with c the nonzero reduction of conj(w)/w. This polynomial cannot vanish at all 25 residues. Now each normalized, a-divided diameter axis reduces to a nonzero vector of the same F₅ norm. Up to multiplying every axis by one scalar in F₅× there are just two sets of unsigned directions: the three lines represented by μ₆/{±1}, or their multiples by j where j²=−2. The reason is that F₅× scales axis norms by squares and the norm of j is 2, a nonsquare.

Let d be the residue difference between two distinct digits, and u,v the oriented reduced axes of any doubles there. On moving endpoints, the change of the true squared length divided by a reduces to twice the dot product with d. Terms divisible by a² vanish after division by a. The dot form is xx′+2yy′. The common factor two and reversing an axis preserve the following cardinalities. An edge touching one double needs ≥2 distinct physical lengths if its projection p=d·u is nonzero. An edge between two doubles requires ≥|{0,p,r,p+r}|, where r=d·v after a possible sign change. Replacing r by −r translates the four-element set and hence preserves its cardinality. Independently it always requires ≥2: if all four physical cross distances agreed, each axis would lie on the perpendicular bisector of the other, giving equal midpoints. Their midpoint residues are different since 2 is a unit and the old pairs occupy distinct digits. Therefore each double has zero projection toward all its occupied unit-norm neighbors, and cannot be adjacent in this bank to a second double.

## Finite check

`node seven-hues.mjs` generates every triangle-free unit-norm support of the required size, translated through zero. At each new digit it excludes exactly those candidates that would complete a triangle of norm one with the added digit and an earlier one. Its orbit reduction uses translations through an occupied digit, all six norm-one rotations and conjugation. For each representative and each of the two common direction sets, it assigns the t double positions and their axes. It prunes only a forbidden nonzero variation in the one-hue bank, a sum of certified local palette sizes above seven, or too few remaining digits. Each extent-independent lower bound is monotone as more axes are assigned. Results below count both direction sets in the visited search states.

| Digits | Supports through zero | Isometry orbits | Visited axis-search states | Surviving assignments |
|---|---:|---:|---:|---:|
| 9 | 127836 | 1276 | 1357 | 0 |
| 10 | 101328 | 930 | 1867 | 0 |
| 11 | 52701 | 451 | 1382 | 0 |
| 12 | 17112 | 147 | 595 | 0 |
| 13 | 3120 | 32 | 143 | 0 |

This exclusion is unconditional in the number of sites and absolute ramification within the stated local hypotheses. The finite calculation is a JavaScript replay. The geometric reduction uses the cited real seven-distance classification, and the full five-adic and unrestricted problems remain open.
