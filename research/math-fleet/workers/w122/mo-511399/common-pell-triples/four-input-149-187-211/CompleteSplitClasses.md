# All positive integral inputs in three rank-three split isogeny classes

For each c in {149,187,211}, consider the rational isogeny class of y²=(1+x)(1+2x)(1+cx). The table gives every primitive triple of positive integers A<B<C in that class for which (1+Ax)(1+Bx)(1+Cx) is a square at any positive integral x. Primitive means gcd(A,B,C)=1. Every unnormalized triple follows by multiplying the three coefficients by a common divisor of a listed x and dividing x by that divisor. Each class has a unique split vertex and exactly one primitive triple attaining four positive inputs.

| c | (A,B,C) | Origin H | All inputs x and positive square roots |
|---|---|---|---|
| 149 | (1,2,149) | 298 | 1 → 30, 3 → 112, 73 → 10878, 924 → 485255 |
| 149 | (21,37,149) | 5513/16 | 3 → 1792 |
| 149 | (49,74,149) | 11026/25 | 1 → 750 |
| 187 | (1,2,187) | 374 | 2 → 75, 24 → 2345, 92 → 17205, 28560 → 93343601 |
| 187 | (37,62,187) | 11594/25 | 2 → 1875 |
| 211 | (1,2,211) | 422 | 4 → 195, 5 → 264, 104 → 21945, 840 → 500569 |
| 211 | (19,35,211) | 7385/16 | 5 → 4224 |

The four marks on the source models already occur in the bounded record searches. The new assertion closes the unbounded Mordell–Weil group, every positive rational origin, and every split vertex in all three cases.

## Rank, torsion, and the odd-isogeny check

Put p=c, q=2c−2. The substitution X=2c(x+1), Y=2cy gives E with Y²=X(X−p)(X−q). The following points are bases of E(Q) modulo the three nonzero rational two-torsion points.

| p | Free generators (X,Y) | Finite places for descent | A Frobenius test prime |
|---|---|---|---|
|149| (298,298), (596,8940), (1192,33376) | 2,3,7,37,149 | 5 |
|187| (374,374), (1122,28050), (11,836) | 2,3,5,11,17,31,37 | 13 |
|211| (422,422), (2110,82290), (2532,111408) | 2,3,5,7,11,19,211 | 17 |

The full split two-descent imposes the sign at infinity and the local Kummer images at the finite places shown. Its rank upper bound is three in every row. The branch points 0,p and the three listed points give five independent Kummer classes. Hence the generated subgroup is saturated at two. Good-reduction orders have gcd four. They bound the rational torsion, which therefore equals E[2]. The verifier recomputes these claims and checks the point equations.

A two-isogenous neighbor is split exactly when the product of the two differences from its kernel root is square. The endpoint products pq and q(q−p) are nonsquares in every row and the middle product is negative. Consequently each two-neighbor has only its dual rational two-edge. If E admits a rational cyclic isogeny of odd prime degree ℓ, compose it with two distinct rational two-directions, one on either side. Transport the directions across the odd isogeny using its isomorphism on E[2]. Viewed from the first two-neighbor the resulting rational kernel is cyclic of order 4ℓ, since the two-edges do not backtrack. The rational cyclic-isogeny classification leaves only ℓ=3. The Frobenius discriminants at the displayed primes are respectively −16, −16, −64, all nonsquares modulo three. This rules out an invariant three-line. Existence of an odd-prime isogeny is invariant along two-edges, so the original E is the unique split vertex of its entire rational isogeny class. [Rational cyclic isogenies, Theorem 1.1](https://par.nsf.gov/servlets/purl/10563321)

## Saturation at every odd prime

For a nontorsion R the canonical height exceeds 1/d, with d=9,8,7 respectively. Write n/m for a reduced abscissa. Its homogeneous doubling forms are (n²−pq m²)² and 4nm(n−pm)(n−qm). At each odd bad prime exactly two roots collide to depth s≤2. Shifting one colliding root to zero is an integral invertible homogeneous coordinate change and preserves the common valuation. For t the valuation of the shifted abscissa truncated to [0,s], the common valuation is 2t and the new t is min(2t,2s−2t). Indeed for 0<t<s the denominator valuation is 2t and the numerator valuation is twice min(2t,s) except for possible extra cancellation at equality. At equality the new valuation is already at least s. For t=s the numerator valuation is 2s and the denominator valuation is at least 2s. For t=0 the reduced double remains away from the collision. Thus at 4R and all its doubles there is no odd-prime common factor. At good odd primes the duplication forms have no common projective zero.

At two, p is odd. For 149 the valuation of q is three. Odd n gives unit numerator. If v₂(n)=1 the numerator valuation is four and if v₂(n)≥2 it is six. For 187 and 211, v₂(q)=2. If v₂(n)=1 the denominator valuation is four and if v₂(n)≥2 the numerator valuation is four. The discounted canonical-height cost is at most r log(2)/6 with r=6,4,4 respectively. On 4R and all its doubles the real abscissa is at least q. Its reduced numerator is at least q, and the first duplication form is at least n⁴(1−p/q)². The archimedean cost is at most log(q/(q−p))/3. Together these yield

    16 ĥ(R) ≥ ½ log q − r log(2)/6 − log(q/(q−p))/3 > 16/d.

Four exact doublings give the reduced numerator lengths in bits below. All later numerators are bounded above by the fourth power of the preceding numerator, so each length gives the upper bound bits·log(2)/512 on its generator's canonical height.

| c | Bits | Upper bounds on the three heights | Upper bound on index |
|---|---|---|---|
| 149 | 797,794,743 | 1.081,1.077,1.008 | 58 |
| 187 | 775,773,1611 | 1.051,1.048,2.184 | 70 |
| 211 | 797,1201,988 | 1.081,1.628,1.340 | 56 |

Balls of radius 1/(2√d) around the lattice points of the full group have disjoint interiors. Their volume π/(6d^{3/2}) bounds the full lattice covolume from below. Hadamard's inequality bounds the basis subgroup's squared covolume by the product of its three height upper bounds. The index squared is therefore less than four times that product times d³. For each odd prime ℓ within the resulting bound, the certificate gives reductions at good primes v≠ℓ. Multiplication by #E(Fᵥ)/ℓ supplies linear constraints on a putative ℓ-divisible combination of the generators; their coefficient rows span the full three-dimensional space modulo ℓ. These exclude all remaining prime factors of the index. All 144 recorded witnesses are recomputed from the equations. Their largest residue characteristic is 2153.

## An unrestricted destination and origin sieve

The shared rank-three all-height verifier applies the elliptic logarithm bound and interval-certified lattice reductions to the full bases above, using the just-proved torsion exponent two. Its final finite search has the following dimensions. The stored coefficient words and torsion shifts identify each surviving point up to sign. [All-height verifier](../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs)

| c | Gram lower bound | Coefficient caps | Oriented words | Pruned | Finite translates | Destinations | Origin tests |
|---|---|---|---:|---:|---:|---:|---:|
|149|0.537|58 → 15|14896|14793|411|12|7909|
|187|0.218|91 → 24|58825|58718|427|15|33548|
|211|0.423|65 → 17|21438|21357|323|11|10596|

For an independent final check, take a destination Z=n/m. A positive origin H with positive inputs satisfies j=Z/H=1+Ax≥2 and jqm<n. The second and third ratios are j(n−pm)/(n−pmj) and j(n−qm)/(n−qmj). They must be integers and the product of the three ratios must be square. In a primitive chart x equals the gcd of the three ratios after subtracting one from each. This separate integer-ratio replay recovers precisely the sixteen marks in the table.

Run `node verify.mjs` in this directory. The three JSON files contain the point sets, finite reduction witnesses, height boxes, every surviving destination and every successful origin test.
