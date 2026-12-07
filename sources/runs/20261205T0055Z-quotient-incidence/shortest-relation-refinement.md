# Shortest modular relations refine the thin-box estimate

**Paper refinement.** For the same fixed distinct odd primes ℓ,r, actual solutions of 4φ(m)=3m+1=N=2^T ℓ^b r^c in J≤max(T,b)<2J, 1≤c≤C≤J^(6/13) number

    O_{ℓ,r}(J^(5/3) C^(11/9) (log(2J))²).                     (R)

Consequently their weight series converges on c≤max(T,b)^(3/11−ε) for any 0<ε<3/11. This supersedes the exponent 1/4 range in thin-third-exponent-box.md. It is still a restricted family at the single positive defect and centre 3/4, not the full derivative theorem.

## A weighted first moment of inverse shortest relations

For a prime p distinct from 2,ℓ,r, write Λ₂(p) for the kernel of (u,v)↦2^uℓ^v in (F_p)^×. Its index is H2. Let λ_p be the minimum sup norm of its nonzero vectors. It is a positive integer because Λ₂ is a finite-index lattice. For any L≥1, the primes with λ_p<2L have total log p at most O_ℓ(L³): for each such prime choose a nonzero vector |u|,|v|<2L, and clear denominators. The prime divides the nonzero integer

    |2^(max(u,0)) ℓ^(max(v,0)) − 2^(max(−u,0)) ℓ^(max(−v,0))|.

Nonzero follows from multiplicative independence, and its logarithm is O_ℓ(L). The product of all these nonzero integers has logarithm O_ℓ(L³), since there are O(L²) vectors; it is divisible by the product of distinct primes under consideration. This does not assume that orders or shortest vectors are equidistributed.

For any finite candidate set of primes P with total log p≤W, W≥1, dyadic splitting at W^(1/3) gives

    ∑_{p∈P} log p / λ_p
       ≪_ℓ ∑_{L=1,2,4,...} min(W,L³)/L
       ≪_ℓ W^(2/3).                                        (A)

Both tails are geometric (L² below the cutoff, W/L above it). The estimate is valid for an arbitrary subset, including the large-H subset. No independence between λ_p and H is used.

## Refined deficient-rank count

The quotient-order count (2) in the preceding paper may be sharpened before summing over primes. For a fixed c, if the intersection of the (T,b)-coset with the box has full affine dimension, its size is O(J²/H2) by the parallelogram/index argument. If the affine dimension is one, its size is O(1+J/λ_p) by the minimum separation along the line; dimension zero contains at most one point. Summing over at most floor(C/t) positive c with t=H/H2 gives the bound

    O(CJ²/H + C + CJ/λ_p).                                  (B)

We deliberately retain the singleton term C, even when λ_p>J. This avoids an unjustified lower bound J/λ_p≥1. For primes in a K-shell with total candidate logarithmic mass W(K), the contribution from the last two terms in (B) is at most O(C W(K)+CJ W(K)^(2/3)) by (A). The first term is handled by the large-order cutoff exactly as in the preceding paper.

## Sum over shells and balance

For K≤C take W(K)≪K⁴, H0=K^(7/2). For K>C take W(K)≪C K³, H0=C K^(5/2). The small-order estimates from thin-third-exponent-box.md are unchanged: O(CJ² K^(1/2)(log(2J))²). The large-order volume term in (B) is O(CJ² K^(1/2)) in either case. The large-order deficient-rank and singleton terms are now respectively

    K≤C: O(CJ K^(8/3) + C K⁴),
    K>C: O(C^(5/3) J K² + C² K³).

Let Y=J^(2/3) C^(−4/9). For 1≤C≤J^(6/13), we have C≤Y, J^(6/13)≤Y≤J^(2/3). Hence the same prefix mass lower bound ≥Y/3 applies uniformly. Summing dyadic K≤Y gives total weighted incidences

    O(CJ² Y^(1/2)(log(2J))² + C^(5/3)JY² + C²Y³).

Indeed the low-K two errors sum to O(C^(11/3)J+C⁵), absorbed by the corresponding high-K upper bounds using C≤Y. Also C^(1/3)Y/J=J^(−1/3)C^(−1/9)≤1, so C²Y³≤C^(5/3)JY². Division by the required prefix mass Y/3 gives

    O(CJ² Y^(−1/2)(log(2J))²+C^(5/3)JY)
      = O(J^(5/3) C^(11/9)(log(2J))²).

This proves (R). With C=floor((2J)^(3/11−ε)) the weighted dyadic block is O(J^(−11ε/9)(log(2J))²), summable for J=2^j. All initial bounded blocks can be absorbed. No claim is made for C comparable to J.

## Refutation attempts and exact status

* A point of a coset need not generate a lattice relation, and a singleton may occur even when λ_p>J. Bound (B) explicitly retains the singleton. The full-dimensional determinant argument never treats a collinear set as full rank.
* Short vectors of different primes can coincide. Estimate (A) uses prime divisibility of the *product* of all nonzero differences, so the prime appears at most once in the left sum and may appear repeatedly on the right. Repeated factors can only increase the bound.
* The use of the quotient restriction t|c is exact even when t=1. The improvement does not require a large t, a large λ_p at every p, or an independent distribution of the two.
* The finite check in shortest-relation-check.py found shortest relations for all 898 prime/base pairs with p<2000 and ℓ in {5,7,11} (p≥7, excluding p=ℓ). Every chosen relation gives a nonzero integer divisible by p, and for each dyadic length shell every prime divides the product over all vectors in that shell's radius. This tests the direction of the product argument; it does not establish the asymptotic bound.
* In this proof only fixed ℓ,r are considered. Bounds in (A) and prefix height comparisons depend on them. The unrestricted three-exponent regime, growing bases, other defects and the all-real derivative root remain open.

The earlier quotient-order Lean helper is running separately. This improved count is a self-reviewed paper proof, not a Lean-certified analytic theorem or an independently reviewed result.


## Permutation corollary

For fixed distinct bases 2, ℓ, r the argument also applies with any one of the three exponents as the thin coordinate: use the other two bases in the shortest-relation product and two-dimensional congruence lattice. All height comparisons, smooth divisor counts, quotient index and packing estimates use only fixed multiplicatively independent prime bases, not the parity of the broad bases. Consequently, for each fixed 0<ε<3/11 the reciprocal-log-square sum over positive exponent triples with min(T,b,c) ≤ max(T,b,c)^(3/11−ε) converges, by a union of three thin sectors. This corollary is a paper result, not a checker verdict; it leaves the genuinely three-large-exponent regime open.

For clarity, the full affine-dimension-two lattice estimate can be proved directly without invoking successive minima. Triangulate the convex hull of the finitely many points of the coset in the box, including every point as a vertex of the triangulation (subdivide edges at collinear points). Each nondegenerate triangle has area at least H2/2 since its two difference vectors lie in the index-H2 integer lattice. There are at least n−2 triangles if there are n vertices, by the planar Euler identity, and the hull has area O(J²). Thus n≤2+O(J²/H2); full dimension itself gives H2≤O(J²) so the additive 2 is absorbed. The collinear and singleton cases instead use the shortest relation and explicit constant in (B). This checks that no rank assumption is hidden in the volume estimate.
