# Closed right matching on every three-level matrix functional over prime fields

Let p be prime, λ≠0, and L a nonzero two-by-two coefficient matrix over Fₚ. Consider the whole region in SL₂(Fₚ)/{±I} with tr(Lx)∈{0,λ,−λ}, using right marks I,S,T,T⁻¹. The table gives a necessary and sufficient condition for embedding two disjoint copies of every source. Each positive case restricts to arbitrary subsets and lifts to all signed congruence preimages. A negative case prevents a right-only matching on the whole preimage.

| Rank of L | Prime | Positive cases |
|---|---|---|
| 2 | p≥11 | det(L)/λ² is outside {−1,−2,−4,−6} |
| 2 | p=7 | det(L)/λ² is 2 or 4 |
| 2 | p=2,3,5 | None |
| 1, write L=vw | p≥7 | v₁v₂(v₁−v₂)(v₁+v₂) ≠ 0 |
| 1 | p=2,3,5 | None |

In the rank-one notation v is a column and w a row, so tr(Lx)=w x v. The condition depends only on the projective direction of v, irrespective of the choice of factorization or the orientation of w. The full-rank proof and independent finite certificates appear in three-trace-determinant-classification.md. The zero functional has the entire group as its three-level region for any λ≠0 and cannot double.

## Rank-one reduction

The map x↦w x is equivariant under all right marks. It ranges over all nonzero rows, and its projection modulo central sign has constant fiber size. For v₂≠0 rescale the image rows by v₂/λ and set u=v₁/v₂. Write the rescaled row as (a,b). The condition becomes e=ua+b∈E={−1,0,1}. A projective class with a≠0 lies in a T-cycle of fixed first coordinate up to sign. Closed T moves shift the trace coordinate e by 0 or ±a. The sole selected class with first coordinate zero is (0,1). Its two forced targets are itself and (1,0). Thus one site is reserved in the a=1 cycle, at trace u.

A cycle with a≠±1 has room for all six requests before other deletions. If also a≠±2,±1/2, the three T-neighborhoods are pairwise disjoint triples and a single removed site still leaves two targets in each. For a=±2 use targets {−3,−1}, {−2,2}, {1,3} in trace order at a=2. For a=±1/2 rescale trace coordinates by two; the three source neighborhoods are consecutive three-site intervals centered at −2,0,2. Their union has seven distinct sites for p≥7 and every pair of intervals has at least five. Removing any single position still permits two marks per source by Hall's criterion (a singleton retains at least two). These arguments also cover p=7, when all seven available sites can be on the same cycle.

## The positive directions

First take u outside {0,±1,±2}. In the a=1 cycle give the middle source (1,−u) its S-image (−u,−1). Its destination has first coordinate ±u, different from 0,±1,±2. Every cycle in that destination class tolerates the one removed target by the preceding paragraph, including u=±1/2. The initial forced site in a=1 has trace u outside {−2,−1,0,1,2}. Its remaining five requests at −1,0,1 are assigned the trace targets {−2,−1}, {0}, {1,2}, respectively. Every other cycle uses only its closed T-neighborhood. Assignments in different cycles are disjoint by the first coordinate.

For u=2 use S on (1,−2) and (1,−3), the middle and left sources of the a=1 cycle. The destination cycles a=2 and a=3 are distinct projectively at every p≥7. Their reserved traces are respectively 5 and 7. The forced upper target has trace 2 in a=1, so assign the four remaining targets there as {−2}, {−1}, {0,1}, in source order. At a=2 the site 5 is outside the explicit six-target assignment at every p≥11. At p=7 this reserve equals −2; give the middle source {0,2} and retain the two displayed pairs for the other sources. The a=3 cycle tolerates one deletion, including at p=7 where it is a half-step cycle. The involution (a,b)↦(a,−b) takes slope 2 to slope −2 while preserving the projective S move and interchanging T with T⁻¹. This establishes every positive case.

## The four excluded directions

At u=0 use (0,1) and the three a=1 sources. All four S-images and T-neighbors belong to the union of the upper point and the five a=1 trace positions −2 through 2. At u=1 the same sources have at most one further target, from (1,−2). In either case four sources have fewer than eight available neighbors. The reflection gives the same obstruction at u=−1. At v₂=0 the selected first coordinates are 0 and a fixed opposite pair. The complete set is T-invariant; the S-image of a suitable (a,0) is also selected. Hence the size of its full right neighborhood is strictly below twice the source count. This applies at every prime.

For p=2,3 the three traces exhaust the field. At p=5 use the exhaustive physical right-mark check of all five finite slopes plus the v₂=0 argument. The checker also reconstructs complete positive matchings and actual deficient subsets through the listed sample primes up to 257. In total 1,545 slope/modulus cases gave 1,460 full matches. The analysis above supplies the uniform assertion at the other primes.

An immediate bilateral consequence covers every rank-one three-level region at p≥7 when either the input column or the output row avoids the four exceptional directions. For the row criterion apply x↦J xᵀ J with J the matrix interchanging coordinates. It exchanges the left and right T-actions and preserves the projective S mark up to side. In the remaining direction pairs bilateral matching can still occur; the exact lower-left criterion is given in three-level-all-moduli.md.

Run node verify-rank-one-three-levels.cjs. Each archived row lists p, u, the projective source count, the maximum number of matched requests, and the size of a deficient subset and its neighborhood in failed instances.
