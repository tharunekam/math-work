# Two four-site Eisenstein blocks with a common two-distance palette

This auxiliary result excludes the remaining dyadic size-four branch with only two even squared lengths. The separate three-residue proof in eisenstein-ramified-review.md settles the full sixteen-site Eisenstein subcase without this enumeration. All rotations and translations in K=Q(√−3) were allowed in the following computation.

By the four-site classification in eisenstein-rigidity.md, common similarity normalizes the two possible block shapes to a rhombus R={(0,0),(2,0),(1,1),(1,−1)} or an equilateral triangle with center T={(0,0),(2,0),(−1,1),(−1,−1)} in the basis (1,i√3). Both shapes have exactly the squared distances 4 and 12 and are invariant under conjugation. Fix one block A and write the other as c+uB, where c,u∈K and u has norm one. The oriented side or spoke of normalized short length two belongs to K, so this parameterization preserves membership in the field. A hypothetical pair of residue blocks has no three collinear and at most five cross lengths, all different from 4 and 12.

Put u=((1−3t²)+2ti√3)/(1+3t²). All norm-one elements of K occur at rational t or at t=∞, giving u=−1. Indeed t is the i√3 coefficient of u divided by 1+Re(u). For fixed t, subtract |c|² from each cross length. The 16 remaining profiles are affine functions of the two translation components, since

$$
 |a-(c+ub)|^2-|c|^2=|a|^2+|b|^2-2\langle a,ub\rangle+2\langle c,ub-a\rangle.
$$

Multiplying by 1+3t² represents each profile as a vector of three integer polynomials, to be evaluated on (c₁,c₂,1). For every mixed triple its collinearity determinant is also an affine profile with polynomial coefficients. The program two_eisenstein_blocks.py enumerates all necessary collisions at a palette budget of five.

1. Choose six profiles. At least two agree at any admissible parameter, forcing one nonzero polynomial-vector normal h. Record all rational roots of a nonzero component of h, covering specializations where h vanishes. Drop the generic relation when it forces a forbidden triple. Choose six profiles that are distinct modulo its span over Q(t). The source records any branch lacking this many representatives.
2. A second collision normal k among these six gives W=h×k. If its final component W₃ is generically nonzero, then every solution outside the recorded rational roots of W₃ has translation (W₁/W₃,W₂/W₃). If W₃ vanishes identically, a finite translation requires the entire W to vanish; include roots of a nonzero component. If a collinearity determinant is identically zero at the generic solution, retain only the already captured exceptional orientations.
3. At an admissible generic translation choose six profiles specialized there and pairwise different as rational functions. A collision among these six supplies a nonzero polynomial in t after clearing denominators, so include all its rational roots. Every branch had six distinct representatives or was already excluded.
4. For each captured finite orientation and t=∞, rerun the corresponding two-collision search on the translation plane over Q, with exact rational affine profiles. All rank-one branches either violated general position or required a second independent relation. Test each resulting intersection for all collinear triples, actual cross lengths, and disjointness from the internal palette.

| Fixed and moving block | Rational orientations tested, including ∞ | General-position placements with ≤5 cross lengths disjoint from 4 and 12 |
|---|---:|---:|
| R,R | 10 | 4 |
| R,T | 14 | 0 |
| T,T | 14 | 0 |

All four R,R placements have cross squared lengths {4/3,16/3,28/3,52/3,76/3}. For genuine distinct dyadic residue blocks, the 2-adic valuation of every cross squared length is strictly smaller than that of every within-class squared length. The common normalization by a similarity shifts valuations of all squared lengths equally. The listed cross value 4/3 has the same valuation as the internal length 4, which prevents every one of these placements from being such residue blocks. Thus no pair survives. The full lists of exact coordinates are in two_eisenstein_blocks.jsonl. Reproduce with `python research/theory/two_eisenstein_blocks.py`.
