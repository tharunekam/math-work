# Completing the explicit rank-one index-16 seed requires two independent rank-three gaps

Use the exact three rows (1,r), (s₁,u₁), (s₂,u₂) defined by four doublings at N=10000 in index16_family.md. The entries here are cube roots. If adding a fourth axis root x>1 gives all nine distinct positive cubes and H(x)≤H(r), then both curves

    Eᵢ : X³+Y³=sᵢ³−1

have rational Mordell–Weil rank at least three. This conclusion concerns the two specific curves and the indicated height ordering. The rank of their common horizontal gap is one.

Fix i; write s=sᵢ, u=uᵢ, D=s³−1. The two known points are P=(s,−1), Q=(u,−r). A further column supplies S=(z,−x) with z³=x³+s³−1; it must also satisfy x³+sⱼ³−1 is a cube on the other row. In Mordell coordinates the curve is y²=x³−432D²; the change of coordinates from a Fermat pair (a,b) is

    X=12D/(a+b),  Y=36D(a−b)/(a+b).

For any such pair define the ordinate w=(a³−b³)/D, and q(T) its canonical logarithmic height under the degree-four duplication map on w, divided by log(2). The logarithmic height estimates in global/rank_one_progressions.md give q(T)≥log₂(H(w))−log₂(6), q(T)≤log₂(H(w))+log₂(46)/3, and q(T)≥log₂(7/2)>9/5 on all nontorsion rational points. For these two explicit twists, the finite preperiodic ordinate list {0,±1,±3} and the point at infinity classify potential torsion. The values w=0 and ±1 would respectively make D twice a cube and a cube, both excluded by exact integral cube-root tests in the checker. Values ±3 require a rational cube root of −2 or −1/2 for the coordinate ratio. The point at infinity of the ordinate is the Fermat identity. With torsion absent, q is positive definite on each rational Mordell–Weil lattice.

If N is the bit length of H(w), then N−4≤q≤N+2. The Gram off-diagonal is (q(P+Q)−q(P)−q(Q))/2. The exact Fermat arithmetic of missing_corner.py gives the following bounds.

| i | q(P) | q(Q) | inner product | smallest Gram eigenvalue lower bound |
|---|---:|---:|---:|---:|
| 1 | [9869,9875] | [9868,9874] | [17/2,35/2] | 19701/2 |
| 2 | [9284,9290] | [9283,9289] | [5/2,23/2] | 18543/2 |

The eigenvalue lower bound is the smaller of the two diagonal lower bounds minus the largest possible absolute inner product. Positivity proves independence. Also w(S)=1+2x³/D. If s=a/b,x=c/e in lowest positive terms, an unreduced numerator is (a³−b³)e³+2b³c³, and a positive denominator is (a³−b³)e³. Because 1<c/e and 1<a/b, both are at most 2a³c³: subtracting gives (a³−b³)(2c³−e³)>0. Thus H(w(S))≤2H(s)³H(r)³. The resulting q(S) upper bounds are 19779 and 19194. In particular if S=mP+nQ then m²+n²≤2. Enumerating the eight integer pairs with that property and requiring x>1, x≠r, H(x)≤H(r) and a rational cube on the remaining row leaves no candidates on either curve. Witness tests check perfect integral cubes of both reduced numerator and denominator.

It remains to exclude rationally fractional combinations of P,Q. Write L=ZP+ZQ, Λ=span_Q(P,Q)∩Eᵢ(Q). A positive-definite planar lattice with minimum squared length ≥9/5 has squared area ≥(3/4)(9/5)²=243/100. For completeness choose a shortest lattice vector and a shortest choice of a complementary generator modulo it; subtracting a multiple of the first makes the inner product at most half the first squared norm in absolute value, while the second norm is at least the first. The determinant bound follows. The squared area of L is at most the product of its two diagonal upper bounds, hence [Λ:L]≤6334,5959 respectively.

For each prime ℓ at most this bound, missing_saturation_axis1.tsv and missing_saturation_axis2.tsv give respective good primes p,q≡2 mod 3 with ℓ dividing both reduction group orders p+1,q+1. These orders follow from the bijectivity of cubing modulo p. Each row gives projective coefficients (a₁,b₁) and (a₂,b₂) for the two images of the ordered points P,Q after applying the scalars (p+1)/ℓ and (q+1)/ℓ. The tables verify their determinant is nonzero mod ℓ. In particular if aP+bQ belonged to ℓEᵢ(Q), reduction and then multiplication by (p+1)/ℓ would kill it; the two reductions force a≡b≡0 mod ℓ. This forbids an index divisible by ℓ, and certifies Λ=L. The argument uses two proven component relations at each prime. It does not require an a priori description of the full reduction group's invariant factors. The torsion-free Mordell–Weil group of rank two, if that were its rank, would equal Λ. Since any completing S is outside Λ, both ranks are at least three.

## Reproduction

From cube-research/global2 run the following.

    python missing_corner.py
    python missing_saturation.py

The latter regenerates all 824+781 two-prime certificates. It uses exact rational arithmetic, reduction to prime finite fields, and a bounded discrete logarithm inside the explicit order-ℓ subgroup.
