# Right matching on three traces: exact determinant classification

For a prime p, a nonzero λ and an invertible coefficient matrix L over Fₚ, put τ=det(L)/λ². The entire sign-symmetric region tr(Lx)∈{0,λ,−λ} in SL₂(Fₚ)/{±I} admits two disjoint labeled copies via the closed **right** marks I,S,T,T⁻¹ precisely as follows.

| Prime | Normalized determinants that admit a matching |
|---|---|
| p≥11 | All τ≠0 except −1, −2, −4, −6 |
| p=7 | 2 and 4 |
| p=2,3,5 | None |

The same criterion holds on full signed congruence lifts. A successful matching restricts to every subset. The four obstructions refer specifically to the right marks. The coefficient matrix itself can be anywhere in GL₂: M=Lx/λ ranges over all matrices of determinant τ and commutes with applying right marks. Write E={−1,0,1} for the allowed traces of M.

## Saturating the upper triangular part

Every upper triangular source must use, in aggregate, every point of its upper triangular source set U and every point of US. Indeed U is a union of complete right T-cycles. Its only other right neighbor is its S-image, outside the upper triangular part. Its closed neighborhood has exactly 2|U| elements. Give those sources themselves and their S-images. In any nonupper first-column cycle (a,c) up to sign, admitting one orientation c≠0, the selected traces are e∈E. Their right T-neighbors have traces e+c and e−c. The upper reserves block the target with trace a exactly when c+τ/c∈E. These are all the upper reserves in the cycle.

On every cycle with c=1, use one extra right S-image from the middle source e=0, except at a=0 where we choose e=1. No such image is upper triangular. They are all distinct and avoid US by cancellation. A source (a,c,e) has d=e−a and b=(ad−τ)/c. Its S-image is [[b,−a],[d,−c]]. In an ordinary oriented cycle of lower entry c different up to sign from 1, contributions from the middle sources have column top ±(c²+τ) and trace ±(c²+τ+1) with matching signs. Thus at a given top coordinate A the middle reserves block only A±1. Both can be blocked only if c²+τ=0, in which case A=0. The exceptional source (a,c,e)=(0,1,1) reserves one target in column (−τ,1), with trace −τ−1.

If c differs up to sign from 1,2,1/2, the three T-neighborhoods e+{−c,0,c} are pairwise disjoint. No two distinct numbers in {A−1,A,A+1} fall in a single such triple: their difference would force c or 2c to be ±1 or ±2. Every trace request therefore still has two available targets in its own triple. This settles all ordinary columns at all determinants, including cases with two middle reserves and an upper reserve.

## Three exceptional column directions

For c=1 an unblocked consecutive triple fits the remaining five requests after the supplemental S-image. If the middle request count is one, assign leftmost two sites to the left source, the center to the middle source and the rightmost two to the right source. If the right request count is one, the corresponding counts are 2,2,1 in that order. For c=2 or c=±1/2 the unrestricted three T-neighborhoods also support all six requests. For c=2 use targets {−3,−1}, {−2,2}, {1,3}; for c=1/2 after scaling all coordinates by two use {−3,−2}, {−1,0}, {2,3} in source order. All of these sites remain distinct at p≥11.

The c=1 rule needs no repair if τ is outside the integers −4 through 1: its upper test is 1+τ∈E, and its supplementary target traces are ±(τ+2) and −τ−1. For c=2, outside the integers −8 through −2, the upper test fails and the possible reserved traces ±(τ+5) miss E+{−2,0,2}. For c=±1/2 the possible upper tests and reserved traces miss the regular assignment whenever 4τ avoids 1,−1,−3,−5,−7,−9,−11. This proves the positive result outside a fixed list of 16 nonzero rational parameters, independent of p.

## A finite rational repair and the four obstructions

For a special c in {1,2,1/2}, start a local set of first columns with top coordinates in E+{−c,0,c} and ±(c²+τ); also include (−τ,1). These columns contain every possible failure of the previous regular assignment. For any local column include the first columns of S-images of its three trace sources when nonupper. One such enlargement suffices in eleven positive rational cases; τ=−1/4 needs two. The local problem assigns two marks to every source in this finite collection. Leave the usual c=1 supplementary assignment in place only for **outside** sources. A local target avoids U and US, and avoids every supplementary image from an outside source. In a column outside the collection permit an S-target only when it is an unselected upper point or its trace is outside E+{0,±c}. This guarantees disjointness from every regular assignment. Removing a local source's former reservation can only free additional targets outside.

The exact rational verifier constructs the local matrices, permitted edges, explicit matching labels or a deficient subset. For a positive rational pattern, the recorded two labeled targets for each local source specialize to Fₚ whenever its finite nonvanishing tests survive. The program first excludes denominator primes. For each pair of local columns and each pair of assigned target matrices it tests both signs, taking the gcd of all cross-multiplied coordinate differences with exact integer arithmetic. Any prime destroying projective distinctness must divide that gcd. It protects nonzero lower entries, the special value ±1 and necessary trace differences for the upper and supplementary reservations; all unselected external targets also retain their trace exclusions. Equalities that hold over the rationals persist under reduction. These tests produce a finite explicit list of exceptional primes for each parameter. At every one with τ nonzero the small local matching is recomputed directly over the prime field, including coincidences among parameter values. The 586 parameter/prime specializations give the stated classification, with seven positive rational parameter cases becoming one of the four negative residues at a particular prime. The largest prime requiring a new finite check is 130,409.

For the four negative parameters, the local checker reconstructs an integral set B and evaluates its **actual full** closed right neighborhood outside U∪US. Its size is strictly below 2|B|. Therefore U∪B is a physical Hall obstruction. The archived matrices in each B remain pairwise projectively distinct and nonupper at every p≥11; no exceptional prime is required in these four cases. Coincidences among their targets can only strengthen the deficits.

| τ | Number of additional sources B | Available neighbors beyond U∪US |
|---:|---:|---:|
| −1 | 7 | 10 |
| −2 | 18 | 28 |
| −4 | 4 | 6 |
| −6 | 6 | 10 |

As an independent check, the program enumerates actual matrices and their four projective right marks for all 91 nonzero determinant cases at p=2,3,5,7,11,13,17,19,23. This gives the entire small-prime classification and independently agrees with the uniform proof at the five larger primes. For a congruence lift use the selected right mark for each base point and copy, and use complete fibers of a deficient subset for the converse.

At the original level n=1301 all 82 signed terminal matrices satisfy a−d∈{0,434,−434}. Here L=diag(1,−1), 3·434≡1 and τ=−9. The full region contains 2,538,251 projective sources with 5,076,502 available distinct matching targets. The verifier's finite rational and finite-field proof applies to arbitrary populations in that region, independently of the observed terminal size.

Run node verify-rational-three-traces.cjs to reproduce all certificates. three-trace-rational-check.json records rational move labels in generated source order (0 self, 1 and 2 the two T moves, 3 right S), the four physical obstruction lists, the exceptional primes and the direct finite checks.
