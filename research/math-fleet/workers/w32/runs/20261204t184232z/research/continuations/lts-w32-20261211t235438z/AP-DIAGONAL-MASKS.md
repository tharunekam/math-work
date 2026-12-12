# Complementary diagonal masks on disjoint split-prime AP triples

Research only; no root solution. Generation 141 continuation.

## Construction and exact absence of free rows

Take distinct primes (p_i\equiv1\pmod4), partitioned into disjoint three-term arithmetic progressions. Write (Q=\prod_i p_i, w_i=Q/p_i, g=\#\{i\}).
At each row take A's digit alphabet to be {(0,0),(1,1)} and B's to be {(0,1),(1,0)}, or reverse the roles. The integer point is the sum of its digits weighted by (w_i). Reduction modulo (p_i) recovers both digits, hence the maps are injective and the two colors disjoint, even after arbitrary nonempty masks of their word sets. Every mixed local difference is a signed coordinate unit vector; in particular all actual mixed edges have the exact same decoded norm word (s_i=1). The global label satisfies (D\equiv w_i^2\not\equiv0\pmod{p_i}) for every i. This alternative has **no target-prime divisibility support**; it is not the desired divisor-cover construction.

For a triple (p,q,r) with (p+r=2q), the symmetric coefficient differences (c_{12}=1,c_{13}=-2,c_{23}=1) have weighted sum
[
c_{12}Q/(pq)+c_{13}Q/(pr)+c_{23}Q/(qr)=(Q/(pqr))(r-2q+p)=0.
]
For each row of the triple, the other triple row coefficients give a nonzero short congruence modulo that row's prime, since the excluded term is a multiple of the prime. Their magnitudes are at most 2, the full permitted box for (s_i=1). Extend by zero to every other row. Thus **every nonzero row is non-free for every actual edge**, regardless of masks, other triples, or their separation. This defeats the sufficient anchor condition proved in ANCHOR-GRAM-ROWS.md, not its conclusion for unrelated families.

The triple relation is actually a difference of Gram matrices: choose local differences (d=(e_x,e_y,-e_x)) and (d'=(e_x,-e_x,e_x)); the off-diagonal Gram differences are exactly ((1,-2,1)). Write (p=q-t,r=q+t). In the three-row problem the two displacement vectors are ((2qt,q^2-t^2)) and ((q^2+t^2,0)), respectively, and have equal squared norm by the elementary Pythagorean identity. Both are attained, since each of the four unit differences is realized by an actual mixed local edge. This equality is not asserted to survive adding other rows; cross terms with the other rows matter.

## Arbitrarily separated blocks and growing weighted mass

The finite Roth-in-the-primes theorem (Ben Green, *Roth's theorem in the primes*, Annals of Mathematics 161 (2005), 1609–1636, DOI 10.4007/annals.2005.161.1609, https://annals.math.princeton.edu/2005/161-3/p11) states uniformly that a three-term-AP-free subset of primes up to (X) has cardinality (o(X/\log X)). The prime number theorem for the fixed progression (1\bmod 4) gives ((1/2+o(1))X/\log X) split primes in ([X,2X]). Greedily remove disjoint nonconstant AP triples until the remainder is AP-free. By the former theorem applied at (2X), the remainder is (o(X/\log X)). The removed primes therefore contribute at least a positive absolute constant to ∑(log p)/p in each sufficiently large dyadic block; all the primes in the block contribute (O(1/\log X)) to ∑1/p. 

For each integer L choose L sufficiently large, arbitrarily separated dyadic blocks with ∑_j 1/log X_j=o(1) (for instance impose log X_j>=L^2 2^j, as well as any specified finite separation thresholds). Use the removed prime triples. Their weighted mass grows at least linearly in L. Every endpoint's distance from the origin is at most √2 Q ∑1/p, hence its physical radius is o(Q), far below the full squarefree CRT period. This is an ordinary mathematical argument using the cited deep theorem, not a newly kernel-verified number-theoretic result.

## Full product obstruction despite complete anchor erasure

With both masks full, (n=2^g). Set (U=X+Y,V=X-Y) for a mixed displacement ((X,Y)). At each row all four independent pairs ((u_i,v_i)\in\{-1,1\}^2) occur. Thus the entire set of squared distances is exactly
[
\tfrac12(S^{[2]}+S^{[2]}),\qquad S=\{\sum_i w_i\epsilon_i:\epsilon_i\in\{-1,1\}\},\qquad S^{[2]}=\{s^2:s\in S\}.
]
Modulo each odd prime the signs are recovered; S has size (2^g), is closed under negation and does not contain zero. Consequently (\#S^{[2]}=2^{g-1}). A finite nonempty set T of reals satisfies |T+T|>=2|T|-1 by the increasing chain from twice its minimum to its maximum plus its minimum and then to twice its maximum. This proves the unconditional complete-palette bound **K>=n-1** for the full complementary-diagonal masks. It is not a count of signatures or an upper envelope. Arbitrary sparse correlated masks are not covered by this full-product argument.

## Exact experiments

See ap-diagonal.js and ap-diagonal-results.json. All sixteen configurations (eight AP and eight non-AP controls) were checked using Cartesian squared differences and a rotated-coordinate norm identity, with exact BigInt local residue checks. The full-mask cases additionally independently enumerate the signed-square sumset. The 3-row AP seed attains 9 instead of 10 labels; the 6- and 9-row full masks attain 528 and 32896, respectively, exactly equal to controls. In the sparse masks, selected by 1000 heuristic swaps each, the AP and non-AP same-word complete palettes agree in all five cases. Optimized counts are 565, 2072, 7927, 3736, 15200, none competitive with the target. Controls change moduli and do not match physical radii. Raw spectra have gcd 1 for odd g and gcd 2 for these even-g examples; no general primitivity claim is made. The replay is same-author independent arithmetic, not external peer review. The comparison supports only the reported finite cases; it does not prove all sparse masks fail.

## Next step

Seek sparse complementary-diagonal masks whose actual mixed pairs preserve many simultaneous AP-based equalities (the full masks are rigorously excluded); or depart from this local alphabet and reintroduce bilateral divisor covers. Do not mistake zero free-row degree or empty prime-support signatures for an attained small scalar palette. No official root acceptance or publication.
