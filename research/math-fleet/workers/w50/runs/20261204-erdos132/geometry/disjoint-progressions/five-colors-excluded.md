# Six pin colors are necessary for two disjoint three-term progressions

Let A be a planar set of at least seventeen sites with at most eight squared distances and no four collinear sites. If two three-term arithmetic progressions on different lines have six distinct pins, their six pins already determine **at least six squared distances**. No assumption on concyclic subsets is needed.

four-colors-excluded.md establishes impossibility for four or fewer pin colors. In the five-color case five-colors-algebraic.md excludes all 68 isolated frames and leaves two parallel equal-step ladders. Their six integer pin coordinates are (−2,0),(0,0),(2,0),(h−2,1),(h,1),(h+2,1), h=0 or 1, with squared norm x²+S y². five-height-cubic.md bounds the degree of S by three. Every exterior site is either in the finite bank of calibrated sites and independent-bisector intersections or on a single three-pair axis. In the rectangular h=0 frame the midline contributes at most two sites since its three fresh squared spokes determine the signed horizontal coordinate up to sign. In the h=1 frame there are no such axes. A real board thus needs nine or eleven bank sites, respectively.

### Completeness of the finite height list

For each h take the union of (i) all nonzero exceptional local-word polynomials of degree at most three and (ii) all pairwise coincidence norms among generic bank spokes and existing colors. In the absence of any such zero, the generic palette bound permits only six bank sites. Integer primitive factorization of every polynomial over Q followed by exact positive-root isolation includes every possible positive real irreducible factor. The rational-root theorem gives 137 and 133 positive rational heights; six have fewer than five pin colors and are already excluded. The retained lists of positive-root factors of degree two or three have sizes 694 (459 quadratic, 235 cubic) and 745 (528 quadratic, 217 cubic).

For a rational height a/b the actual bank is obtained by the two rational projections for rank-two local words and the exact real quadratic circle–line intersections for rank-one words. five-height-rational-grade.js checks the positive integer radii, jointly prescribed pin colors and mutual distances; four-collinear tests also include the six pins. Eighteen candidate palettes across both shapes required mutual-distance checks. These leave a single palette in the rectangle S=48. Its three fresh values are 12,28,36, so the required central midline spoke (12+28+36−8)/3 is not one of them. With no midline points all eleven exterior sites must come from the bank, whose exact maximum for this palette is nine. All rational heights are therefore excluded.

### Irrational-height reduction preserving cardinality

For each retained irreducible quadratic or cubic f, base-change the height parameter to a root of f. Each possible bank site is either the specialization of an existing generic bank site or a new site from an exceptional local word. A new rank-one local word can impose only an affine compatibility condition and therefore cannot first occur at an irrational height. Every genuinely new site has two independent difference equations giving its p and S q as affine rational polynomials in S. The grade checks f divides the exact local support, and enumerates the rational projections of all such words. Distinct projection expressions of this kind cannot coincide at an irrational root unless their affine coefficients already agree. If an extra location also appears incidentally among specialized generic locations, retaining both only increases the upper bound.

Choose a prime p congruent to 3 modulo 4 and a residue t with f(t)=0. Require t and all evaluated denominators to be nonzero and retain five distinct nonzero base colors. Reduce the candidate coordinates and their pin colors into the quadratic field over F_p represented by i²=−1. Each generic bank location and its pin colors use at most one squarefree radical in Q(S); all radicands specialize into the prime field. Both formal conjugate branches are present in the generic bank. Choose the same modular square root wherever a given symbolic radical occurs in a location and its spokes. Reversing that choice exchanges the two conjugate records and leaves this entire candidate multiset unchanged. Thus no compatibility of sign conventions between unrelated radical classes is required. More formally, localize the subring of the actual number field at the finitely many denominators and use a prime above t; integrality of the square roots supplies reduction to an algebraic closure of F_p. A real candidate set lifts to distinct formal records (and, for exceptional words, distinct rational-function records). The specialized modular signs give precisely the same multiset used in the enumeration. The program keeps equal modular coordinates with their full multiplicities. Collisions of lengths with each other, with an old color or with zero are allowed. All these operations enlarge the possible modular candidate sets.

Test unions of up to three new reduced pin colors. Every physical collection of bank sites yields one such union. When necessary, search all subsets for mutual compatibility: distances between their coordinates must take values among the five old colors, the union of chosen fresh spokes, and at most three minus the size of that union additional colors. This check allows even coinciding point coordinates, as required for sound reduction. Of the 1,439 factors, 1,412 fail from the pin-spoke count alone. The surviving twenty-two rectangular and five staggered factors are all quadratic. Exact finite-field mutual-distance searches leave no palette of the required cardinality at any of these remaining 27 factors. The corresponding prime, height root and capacities are listed against every irreducible factor in five-height-irrational-receipt.json. This closes the five-color case.

### Replay

From this directory run:

```sh
node five-frames.js
node five-banks.js
node five-height-quartics.js
node five-height-rational-terminal.js
node five-height-inputs.js /tmp/w50-disjoint-height
(cd /tmp/w50-disjoint-height && python /path/to/this/directory/five-height-factors.py)
node five-height-irrational-terminal.js
```

The two heights0/1.json files emitted in the scratch directory concatenate as the two entries of five-height-quadratic-cubic.json in this directory. The earlier four-color replay is listed in four-colors-excluded.md. DisjointTriples-receipt.json binds the official Lean 4.33.1 native grid/Gram identities. The eliminations above are independently replayable ordinary exact computations; the full six-color lower bound has not been kernel-graded.
