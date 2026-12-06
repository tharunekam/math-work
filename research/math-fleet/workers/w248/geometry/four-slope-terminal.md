# Terminal spheres on four primitive-vector lines of arbitrary unit slope

Fix n≥4 and an invertible λ modulo n. Suppose each terminal matrix of the original signed word metric on SL₂(ℤ/n) has first column (a,c) on one of

    c=0,   a=0,   a=λc,   a=−λc.

Then the signed penultimate sphere has at least as many elements as the terminal sphere. The modulus and the number of terminal points are unrestricted. The four lines may depend on the modulus. At λ=±1 this covers arbitrary unions of scaled coordinate axes and diagonals, independently of the number of occupied quarter-turn classes.

Even levels follow from the marked bipartition, and all odd n=5,…,17 were independently walked in all-moduli-thirty-six-small.json. Suppose n odd, n≥19. Let F be the last sphere. Inversion and reflection interchange the possible first and last diagonal entries in each nonzero c-sheet. Primitivity makes all its c units under the displayed four-line condition. Therefore both normalized coordinates x=a/c and y=d/c lie in {0,±λ}. The earlier marked-normalizer theorem excludes x=0 and y=0 on c²=±1. Use disjoint closed targets as follows.

For unprotected unit sheets not reserved below, the closed bilateral translation neighborhood doubles the sources. Their grid has at most nine sources. Its neighborhood is the literal integer-grid neighborhood on connected pieces since n≥19>2·9, and the integral grid size bound is ≥2k for k≤9 (prime-thirty-four-terminal.md). On protected sheets where c²=±1, there are at most two sources in each row, and they double by right translation inside the row. This leaves row x=0 available for the left rotations of the marked c=0 triangular elements with a²=±1. Each of these uses itself and that distinct rotated target.

## Unmarked triangular classes and the associated axes

Let a,d=a⁻¹ with a≠±d correspond to any occupied unmarked upper-triangular coset. The four different cosets with upper-left ±a,±d have the same upper-right residue set A=−A by reflection, inversion and central sign symmetry. Distinct reciprocal signed pairs {±a,±d} are disjoint. Write k=|A|, K={0,±a,±d}, L=|A+K| and ε=1 if 0∈A, zero otherwise. All four cosets supply L closed translation targets per coset. At k≤4 they already double in themselves since L≥min(k+4,9) by Kneser's theorem, leaving their nonzero sheets to the standard grid argument.

Suppose k≥5. The same small sumset bound gives L≥9. Left/right rotating the four A-cosets supplies two axes of k points in each of the four signed c′-sheets c′∈{±a,±d}, with exactly ε shared origin. There are at most five terminal sources on the axes of each such sheet. Write z_c for this actual number, i_c for the overlap of those z_c sources with the two rotated axes, and add these axis sources themselves where new. The other nonzero terminal sources on these sheets have x,y∈{±λ}. They can be separately doubled using themselves and suitable right-translation targets avoiding both axes: each of the two opposite nonzero cycle labels ±λ can be mapped to a different adjacent nonzero label outside the pair. In centered representatives ±t, move toward zero when 2≤t, except that at t=1 one moves to ±2. These moves preserve the nonzero x and are injective.

Counting these triangular and axis contributions reduces doubling exactly to the sufficient inequality

    4L ≥ 4ε + Σ_(c′=±a,±d) (z_c′+i_c′).

Indeed the total targets already counted are 4L + Σ(2k−ε+z_c−i_c) against required 8k+2Σz_c. In the c′=±a pair the two rotated axis lists, expressed in the actual other diagonal coordinate (before division by c′), are just A up to sign. The available terminal axis labels are 0 and ±λa. Thus i_c≤2p−ε where p=|A∩{0,±λa}| (if ε=1, both lists contain the single origin, whether or not that origin is terminal). For c′=±d the same holds with q=|A∩{0,±λd}|. Since z_c≤5, it suffices that

    L ≥ 5+p+q.

The integer p+q is even, since A=−A and λ,a,d are units. The bound L≥9 suffices unless p=q=3. Then λK⊆A. For λ≠±1 the addition lemma below gives L≥|K+λK|≥11, as required.

For λ=±1 and p=q=3, all five elements of K belong to A. The actual diagonal matrix diag(a,d) is terminal, as are each of its left-translation neighbors (upper-right ±d) and right-translation neighbors (upper-right ±a). A shortest word for it must have some final-letter predecessor, so at least one of its right rotations has smaller distance; both signed rotation targets have the same distance because their lower-left entries are nonzero and a rotation sign may be flipped. Likewise both left rotation neighbors are in the preceding sphere. Doing the same for the four diagonal representatives excludes the antidiagonal origin in each of the four c′ charts. Thus z_c≤4 and i_c≤4 in these sheets. The right side in the sufficient inequality is now at most 4+4·8=36, paid by 4L≥36. This last step uses the terminal level rather than a general subset of the group.

All reciprocal pairs use disjoint c=0 cosets and nonzero unit sheets. Marked pairs and the remaining ordinary grid sheets were handled separately. The at least 2|F| closed targets therefore prove the terminal comparison.

## An additive lemma on symmetric unit five-sets

In ℤ/n with n odd and n≥19, let K={0,±a,±d} where a,d are units distinct up to sign. For every unit λ≠±1 one has |K+λK|≥11. By symmetry the sumset has odd cardinality. If its stabilizer H is nontrivial proper, both K and λK represent at least three cosets of H (their zero and opposite unit residues are distinct in the proper odd quotient). Kneser's bound then gives ≥5|H|≥15; full stabilizer gives n. If H is trivial, Kneser gives ≥9.

Suppose |K+λK|=9. Each of the two symmetric five-sets contains no entire coset of a nontrivial subgroup: the zero coset contains only its zero from the five-set, and a nonzero coset and its distinct negative together have at least six elements. The aperiodic equality case of Kemperman's critical-pair theorem therefore makes (K,λK) an elementary pair. Indeed in Theorem C(i,ii) of the reference below, their differences from the elementary parts are unions of full nontrivial subgroup cosets, and so both differences are empty. Of the elementary types, neither set is a singleton. Types III and IV would put both into cosets of a subgroup of order 9 or 10; K contains zero and a unit and therefore generates the full group of size at least 19. The remaining case is two five-term arithmetic progressions with a common difference e. The common step is a unit since K generates. A symmetric five-term progression in an odd circle of size at least 19 must be {0,±e,±2e}: reflection interchanges its endpoints (equivalently its two centers would give a nonzero period, impossible for a five-consecutive-block in a longer cycle). Thus λK=K and λe∈{±e,±2e}. The second pair of options would put 4e into this same five-term interval, impossible for n≥19. Hence λ=±1, a contradiction.

References: M. DeVos, [A short proof of Kneser's addition theorem](https://arxiv.org/abs/1303.3539), and V. F. Lev, [Critical pairs in abelian groups and Kemperman's structure theorem](https://arxiv.org/abs/math/0508179), Theorem C and its four elementary types.

The deterministic verifier checks the additive claim independently on all 151,344 ordered unit parameters in normalized K={0,±1,±d} for odd 19≤n≤111, excluding λ=±1 and d=±1. These finite checks supplement the proof. Of the 187 odd signed terminal sets with complete coordinates, 114 satisfy a four-line criterion for some unit λ. Seven require a value other than ±1, and 26 of the 114 have more than 36 terminal endpoints.
