# Three consecutive comparisons in every signed upper tail from 1025 through 1200

For each of the 176 principal levels (1025\le n\le1200), let D be the diameter for the registered four signed marks. This audit gives separate lower certificates for each of the three inequalities

    h[D-3] ≥ h[D-2] ≥ h[D-1] ≥ h[D].

It also certifies the fourth inward inequality at 162 of these levels. The 14 fourth comparisons outside the certificate are listed at the end. The full source polynomials were already known from the independent row-fiber computation at d1c7421c3254f1bc1e7fcdb25f4eb5ab80c02762. The point here is to obtain lower bounds from a smaller height oracle and terminal coordinates. The calculation of a lower bound at radius d takes only masses at strictly greater radii. The actual mass at d is used afterwards to cross-check it.

## Bilateral propagation of the marked distances

Write \(R_k=|T^k|_Q\) and \(V_k=|ST^k|_Q\) in the projective quotient Q. The true signed distances of the six displayed matrices are

    |T^k| = R_k,       |−T^k| = V_k+1,
    |±ST^k| = |±T^kS| = V_k.

For the first formula a pure translation spelling for the projective element, if used, lifts to the positive diagonal, and any spelling containing a rotation can switch physical sign with equal length. The pure translation assertion uses n>2. A signed word spelling −T^k must contain a rotation. Moving its initial translations to its end preserves the target since the target commutes with T. Deleting the first rotation then gives a projective spelling of ST^k. Conversely prepend a rotation to any such spelling and select its physical sign. The rotated matrices do not belong to the pure translation subgroup, so their two lifts have equal distance. Inversion and the isometry given by conjugation by diag(1,−1) identify the two orderings of the rotation and translation.

Start with the exact terminal coordinate set F at height D. At step j adjoin the six displayed families at exact height D−j and all left and right marked neighbors of the preceding set. At odd n also keep the preceding set. Every resulting element has distance at least D−j by the word metric triangle inequality. At an even modulus, reduction mod 2 followed by sign on SL₂(F₂)≃S₃ sends each mark to odd, so every resulting element has distance congruent to D−j mod 2. Let b be the cardinality of this set. Then h[D−j] is bounded below by b minus the sum of all strictly higher masses, restricting to the same parity at even n. The number of distinct seeds at that exact rank is a second independent lower bound. The last two bounds together suffice at 176, 175, 175 and 162 levels at the successive steps.

## The two remaining comparisons at steps two and three

- At 1035 the two highest signed masses are 2 and 24. The full upper tail at d=50 has cardinality 26. The proved all-level signed upper-tail theorem in `geometry/all-level-signed-upper-tail-descent.md` applies because 26≤31 and n≥4. Thus h[49]≥24. At the next step, the explicit parabolic lists alone contain 136 distinct elements of height 48, which already exceed h[49]=106.
- At 1105 the diameter is 53 and h[51]=32. The four terminal matrices at height 53 generate a set of 80 positions by at most three bilateral marked moves. The usual subtraction certifies only 30 at height 50. The accompanying file supplies original signed words of exactly 50 letters for 34 distinct points in this set. Their triangle lower bound is 50 and the literal words supply the upper bound, giving h[50]≥34. The checker multiplies each of the 34 words from the identity, and independently confirms membership in the three-step set.

To discover the words, bound the entries of an integral determinant-one lift by 250,000. Enumerate bottom rows (C,D) congruent to the target bottom row. If gcd(C,D)=1, Bézout gives one top row (A,B). All others are (A+kC,B+kD). The target residues determine k mod n uniquely because (C,D) is primitive mod n. Try the feasible k in the height box. Left/right rotations and a possible overall sign move the lift into the nonnegative matrix monoid; Euclidean subtraction reduces it to its explicit product of upper and lower positive shears. Expand the lower shears as S T^{-k} S^{-1}, cancel the rotations at the endpoints, and set the appropriate signed rotation. The stored original finite words make this discovery procedure unnecessary for the certificate.

## Reproduction and limits

Run `node geometry/verify-parabolic-propagation.mjs` from the worker directory. The verifier also accepts the row-fiber directory as its sole argument. It verifies the SHA-256 of each of the seven original decompressed JSON-lines packets. For every radius the accompanying data give the higher coefficient being compared, the independently measured true coefficient, the located-set size, the exact seed count, the ordinary subtraction lower bound and the final certified lower bound.

The fourth inequality lacks a certificate by these methods at 1029, 1067, 1087, 1089, 1091, 1101, 1103, 1109, 1115, 1135, 1141, 1149, 1151 and 1169. All original finite polynomials in this range satisfy it. None of these finite certificates proves unrestricted unimodality.
