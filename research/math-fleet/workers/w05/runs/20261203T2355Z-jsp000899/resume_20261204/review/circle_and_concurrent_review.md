# Independent review of the circle obstruction and concurrent matching lemma

Reviewer: root, independently of the mathematical source author. Both statements pass ordinary mathematical review with the finite certificate independently reproduced below. Neither is a complete solution to JSP-000899 or an original-target Lean receipt.

## Elementary matching lemma

Source `../concurrent_review/concurrent_extremal.md`, SHA-256 `3d94cf5e7c10a8578021e55e7351f67b6ae6ccd4a3605f0887fbd72225f03780`.

The palette S of nondiameter chords is invariant under t↦4R²−t. A noncentral off-circle site exists: all points on one circle already exceed the distance budget, and the center is excluded by an antipodal collinear triple. Since the diameter graph is exactly a matching, this site's spokes are nondiameter values; the two-circle intersection bound makes their palette exactly the full d−1 nondiameter palette T. It is invariant under t↦2(R²+r²)−t. Their composition translates S by a nonzero amount into T. If |S|=|T| this contradicts extrema; if |T|=|S|+1 the directed translation paths show S is one arithmetic progression.

I verified the equality case using projective angles rather than assuming the circular equality classification: |B−B|=|S|+1=|B| forces B to be a finite subgroup coset of R/πZ. The endpoints are a regular 2(d−1)-gon. Its first two nondiameter squared-chord gaps differ for d−1≥5, including the equality endpoint d=6. This closes the contradiction and checks every step of the earlier scheduled proposal.

## Populated-circle theorem

Source `../concurrent_review/populated_circle.md`, SHA-256 `2a9da91a7a35e5f87df231898f7fc6c22b1dce2c8368685994eefadfe2aee759`.

The exact scope is: k points on a circle and a point off that circle and its center, with at most d≥6 global positive distances, imply 3k≤4d+2; if the sampled circle has an antipodal pair, 3k≤4d. No no-three-collinear hypothesis is needed for this local statement. The no-three-collinear hypothesis is used in applying the result to the original counterexample.

For angular A, the difference-set bounds |A−A|≤2d+1, or ≤2d when antipodes occur, have the correct endpoint count. Under the negated conclusion, each permitted translation preserves more than half of A. Intersecting the two large supports shows closure under addition of A−A, hence it is a finite subgroup. This elementary argument supplies the full grid without an external inverse-additive theorem. Every grid chord occurs in the actual sample because the difference set is the entire subgroup.

At least ceil(k/2) distinct spokes occur. Since k>d there is a repeated spoke, so the external point is on an angular half-step axis. Its spectrum overlaps the original grid palette in at least floor(q/2)+ceil(k/2)−d≥k−d>d/3 entries.

I opened and checked the original Beukers–Smyth paper, *Cyclotomic points on curves*, Section 4.1, at https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf . Its bound is for complex coefficients, so it applies to an arbitrary positive real radius. The displayed Laurent polynomial has area-two Newton polygon. A positive-dimensional torus coset cannot occur: when both exponents are nonzero its nonzero constant term r²−1 remains, while a zero exponent leaves unmatched extreme terms of the other variable. Thus there are at most 44 torsion pairs. A shared length normally supplies four pairs; the two possible axial spoke values and one possible old diameter cost at most six in total, including overlap of these exceptions. Hence I≤12 and d≥36 is excluded.

For the finite cases I specifically checked the reduction issues that a prime-field scan alone would not justify. Two distinct common lengths express r as a ratio in the cyclotomic field. A split prime and a primitive root preserve distinct trace values, so the denominator and numerator stay nonzero. If the reduced radius is 1 or −1, trace injectivity lifts each corresponding signed trace equality back to the complex field. Two distinct matched equations then force the real radius itself to be that excluded value. Thus a valid real off-circle radius cannot disappear into an omitted residue, and the finite-field computation supplies a rigorous upper bound.

The author's Python program enumerates quadratic roots. I wrote a separate C++ verifier that instead directly evaluates every permitted radius in each finite field, checks primality and exact root order, checks every trace equality, and counts old-chord hits. It covers all 69 grid orders 3 through 71. The independently obtained maxima agree in every order and parity. A separate Python loop checked all 1,935 antipodal and 3,795 general threshold triples; each lower bound exceeds the certified upper bound, with minimum margin one. The compiler and run both exited zero. Exact source, output, commands and hashes are recorded in `circle_direct_receipt.json`; this is an integer certificate, not a Lean checker result.

Finally, the counterexample application handles the exceptional possibility of all sites on one circle, or a circle plus its center. In the latter case the odd number 2d+1 of circular sites and the palette count force the complete regular odd polygon. Its radius is a new length because an odd cyclic angular group contains no element of order six. Therefore the needed off-circle noncentral point exists.

The result excludes sufficiently populated circles and bounds concurrent diameter pairs. It does not force an arbitrary configuration to contain such a circle; the unrestricted conjecture remains open in this work.
