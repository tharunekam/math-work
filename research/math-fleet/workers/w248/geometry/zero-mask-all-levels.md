# Sharp neighborhood doubling for the zero-entry surface at every level n ≥ 10

For m≥2 let Q_m=SL₂(ℤ/m)/{±I}, and let Z_m be the set of its projective classes having at least one zero entry. Use the closed neighborhood formed by the identity and left or right multiplication by s, t, t⁻¹. Then

    |N(X)| ≥ 2|X| for every X ⊆ Z_m   if and only if   m ≥ 10.

The constant two is optimal at every passing m. More generally, let m≥10 divide n and let X be **any subset of the original signed group** SL₂(ℤ/n) whose reduction modulo m lies in Z_m. Then its actual closed bilateral marked neighborhood has at least 2|X| members. Each retained step has registered signed word length at most one. Thus an original sphere with this residue support satisfies g_d≤g_(d−1)+g_(d+1). At the terminal radius this gives g_D≤g_(D−1), irrespective of the terminal population or size of the fibers over Z_m. The implication requires the stated support on that actual sphere. The original unimodality assertion allows every support.

## One rational calculation for infinitely many primes

The proof of zero-mask-large-prime.md provides a universal rational flow. Its source label alphabet is E={∞,0,1,−1,2,−2}. Let T and U be its one-step and two-step enlargements under the marked projective operations. They have 10 and 16 points. For every prime p≥17, all 16 points of U are distinct modulo p. The 102 ordinary source types and 394 incoming target types in verify-zero-mask-rational.mjs provide integer weights w with source sum at least 43 and target sum at most 17. An ordinary zero-entry source takes at most two points of U into U. In the final allocation give each such marked operation weight 2w/43.

Every exceptional source over the finite field is a reduction of one of 49,170 rational matrices P: one can select the base zero-entry incidence and two more incidences on U. A projective transformation is determined by the resulting three distinct points and three distinct images. Conversely, all reductions of P are exceptional. The matrices in P are primitive and primitive representatives for their seven marked images Y have determinants supported at the primes ≤13. The new verifier checks this on the full list P. Unimodular left/right multiplication preserves primitive representatives and determinants up to sign. The archived rational allocation sends 86/43 out of every P point, and every Y point receives at most 43/43 even after the rational ordinary incoming weights are added. This is verified directly from the eight published flow files, with exact integer numerators. There are 218,604 rational Y points.

It remains to justify specialization to each prime. Write O for the one-step enlargement of U, a list of 26 rational directions. Every y∈Y has at least three O-to-O incidences, since it is one step from a matrix with three U-to-U incidences. Reduce each rational point in y(O) to primitive coordinates (a,b); there are 62,790 distinct image directions across the entire Y list. For every (c,d) in O take |ad−bc| when nonzero. The 3,980 distinct positive integers so obtained are at most 6,471; 562 distinct primes ≥17 divide any one of them, the largest being 6,211. These are computed by trial division.

For a prime p≥17 outside this list, elements of O remain distinct because the identity is in Y. Exactly the same O-to-O incidences hold at y over the two fields. If two distinct y,y′∈Y coincided modulo p, y′ would agree with y on three of these O-to-O pairs already over ℚ, forcing equality over ℚ. Hence all Y points remain distinct. The zero-entry condition and the six-direction ordinary type of any one-step inverse neighbor of y are determined by incidences between O directions at y. They therefore specialize identically. In particular an outside rational ordinary neighbor which became an exceptional one would have the same marked image as the corresponding member of P; injectivity on Y forces equality of the two rational images and hence of the two neighbors. Thus the rational allocation specializes exactly, including its reservations for external arrivals.

For the 543 candidate primes above 99 we make two less conservative direct tests. For every rational inverse neighbor x of every y, a nonzero entry of an x having no zero entry can acquire a zero only at a divisor of that entry. If x is a zero-entry external neighbor, compare all image directions of x(E) with the elements of E, factoring the nonzero determinants. This checks preservation of the entire ordinary label and zero predicate. For each prime with no such possible contact change, test that the normalized four-entry codes of **all 218,604 targets Y** are distinct over that field. These two tests are precisely what the specialization argument needs. Exactly 233 primes above 99 remain, with largest value 2,083. In this residual list 104 meet the contact screen and 129 first fail target injectivity. Every operation used in these tests is over bounded integers or the stated finite field.

## Finite-field repair and verification

At each of those 233 primes, deduplicate the actual reductions of P in PGL₂(𝔽_p). Enumerate their actual marked images in the finite field. Count each use of an operation once when reserving ordinary arrivals, even when two operations have the same geometric source and target. The exact residual capacity of a target is 43 minus the sum of the 2w contributions from its ordinary inverse neighbors. An ordinary neighbor type is calculated from its modular action on E. Construct the integer flow problem with source demand 86 and target capacities equal to these residual capacities. The implementation finds an integral assignment, checks that each exception sends exactly 86, and checks the actual load of every target against its own capacity. Across these 233 separate networks the exact run funded 11,124,982 distinct exceptional source instances with 956,748,452 integer tokens. Every network converged in at most seven augmenting-level rounds. Away from those targets only the ordinary allocation is present, with load bounded by 34/43. Integer exactness is sufficient: all projective codes stay below the exact integer limit of IEEE binary64 throughout the tested range.

The separate rational certificate and this finite computation jointly cover every prime ≥101. Small bases are checked without a sparsity assumption on the projective line. Enumerate every determinant-one matrix with a zero entry over ℤ/m, identify signs, and use an integral matching from two copies of each source to actual allowed targets. A zero entry forces the two entries in the other determinant term to be units with product ±1, proving exhaustiveness also at composite m. All levels 10 through 99 have a full matching. For the remaining eight small levels the verifier extracts and checks strict deficient sets:

| m | Sources | Closed neighbors |
|---:|---:|---:|
| 2 | 6 | 6 |
| 3 | 10 | 12 |
| 4 | 13 | 20 |
| 5 | 36 | 60 |
| 6 | 17 | 31 |
| 7 | 66 | 124 |
| 8 | 36 | 70 |
| 9 | 52 | 102 |

A passing divisor transfers its allocation to every multiple, in both signed and projective groups: use the weight of the corresponding residue and the same actual operation at the larger level. For each fixed operation a target has at most one possible preimage; its total incoming load is bounded by the one at the residue. Each physical source has outgoing sum at least two. A projective rotation is lifted consistently to one of its two signed generators; both are allowed in the original metric. Conversely, a deficient residue subset lifts in full from Q_m to SL₂(ℤ/m) with exactly the same ratio for the full closed signed neighborhood, since its full preimage is invariant under both central signs.

Here is the elementary divisor coverage. If n has a prime divisor ≥11, that prime passes. If all odd prime factors are 3,5,7 and the odd part is at least 11, it has a divisor among 15,21,25,27,35,49. In the remaining case the odd part belongs to {1,3,5,7,9}. For n≥10 some one of 10,12,14,16,18 divides n, unless n itself is already an odd passing base. All of these small divisors pass the direct check. This proves the claimed classification.

## Sharpness, including one more linear condition

In the integral projective group the balls at radii 0 through 4 have sizes 1,4,10,20,36. Exactly 18 of the 20 points in the radius-three ball have a zero entry. Their full closed bilateral neighborhood has exactly 36 points and equals the radius-four ball. This is the 18-point sharp witness archived in zero-entry-congruence-mask.md. Its points and all its neighbors keep distinct classes at every m≥9 by the bound four on their entries.

The two other points of the radius-three ball are t s t⁻¹ with representative [[1,−2],[1,−1]] and t⁻¹ s t with representative [[1,2],[−1,−1]]. Adding either one to the 18 sources leaves their neighborhood inside the same radius-four ball, since left and right multiplication both increase distance by at most one. Thus 19 sources have just 36 closed neighbors. In particular enlarging the zero-entry support by the single relation a=c (or a=−c) suffices to destroy arbitrary-subset doubling for all m≥10. The equality example and this obstruction lift to the full signed group by taking both signs.

## Reproduction

From this directory, run `node verify-zero-mask-rational.mjs` to check the ordinary table and the rational allocation against all eight stored certificate shards. Then run `node verify-zero-mask-all-levels.mjs all` to regenerate all candidate primes, every direct small-base test, every modular repair, and compare each result to zero-mask-all-levels-results.json. The command `node verify-zero-mask-all-levels.mjs prime 2083` checks a single recorded modular patch. The finite computations are exact executable certificates in JavaScript. The independent Lean input for the original m=11 matching is tracked separately; this all-level argument has not been kernel-checked in Lean.
