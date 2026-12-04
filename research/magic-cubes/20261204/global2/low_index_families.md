# Rank-one configurations at indices eight and nine and their missing fourth axes

On the Fermat curve E_d with equation X³+Y³=d=A³−B³ let G=(A,−B), and denote its signed multiples [j]G=(Uⱼ,−Lⱼ). For signed k,n,m use the three rows (1,Uₖ/Lₖ), (Lₙ/Lₖ,Uₙ/Lₖ), (Lₘ/Lₖ,Uₘ/Lₖ). Their common cubical column gap is d/Lₖ³. The following two rational specializations have six positive distinct roots and satisfy both strict projective axis-height inequalities.

| (A,B) | d | k,n,m | Three rows, approximate | Axis height bit lengths |
|---|---:|---|---|---|
| (23,22) | 1519 | −8,1,2 | (1,1.857099), (3.358638,3.511304), (1.404983,2.014741) | 267,264,267 |
| (7,3) | 316 | 9,1,−3 | (1,2.679884), (1.159535,2.705583), (1.240566,2.721437) | 231,229,229 |

The rational group-law formulas in low_index_seeds.py define all roots exactly and verify distinctness, positivity, cube identities and weak height inequality. In both displayed cases the height inequalities are strict; they can also be read off the actual numerator comparison at the shared-denominator indices. The rank bounds from PARI/GP are [1,1] on both twists, and each rational torsion group has order one. For d=1519 the uniform canonical-height argument bounds the index of G by 8. At good primes 5,11,29,41 its reductions prove global nondivisibility by 2,3,5,7 respectively. For d=316 the index is at most 6; the reductions at 5,11,29 prove nondivisibility by 2,3,5 respectively. Thus the marked points have full rank-one group indices exactly 8 and 9. Only the k=9 example and its sufficiently close neighborhood have the pivot numerically larger than both neighboring axis roots.

## Each seed gives an unbounded family on its rank-one rational twist

Use the parameter t=−X(G)/Y(G), so that ratios are unchanged on scaling the two coordinates of G. On the constant smooth Fermat cubic X³+Y³=1 over an algebraic closure take L_j to be minus the second affine coordinate of [j]P; U_j denotes the first. These are rational functions of P; their ratios Lₙ/Lₖ and Uₖ/Lₖ descend to t because simultaneous multiplication of both coordinates by a cube root of unity commutes with multiplication by every integer. Write R=Uₖ/Lₖ, S=Lₙ/Lₖ. For n|k and a point of the Fermat cubic at which Lₙ has a pole, [n]P is one of the three projective points at infinity. Those are the identity and two further flexes of order three. If [k/n] sends that point to infinity, the pullbacks Lₙ and Lₖ have matching simple poles. In fact the three points at infinity form a subgroup: the two other flexes are inverse since negation interchanges X,Y and maps [1:−ω:0] to [1:−ω²:0]. Thus every multiple of an infinite point is one of these three, so Lₙ/Lₖ is finite there. At a pole of Lₖ where Lₙ is regular, S is zero. All remaining possible poles of S occur at Lₖ=0; there Uₖ is nonzero and S has pole order no larger than R. As a result the pole divisor of S is bounded by that of R. If the degrees in t are equal, the pole divisors are identical and the two rational functions have a common homogeneous denominator, choosing all three defining forms integral. The same argument works for signed integers.

By the degree formula in index16_family.md, at (k,n,m)=(−8,1,2) the respective degrees of (R,S₁,S₂) are (64,63,64). At (9,1,−3) they are (81,81,81). In a same-degree pair let R=F/H, S=J/H with identical homogeneous denominator and with F,H and J,H coprime as polynomials. At a rational parameter t=a/b in lowest terms the two integer common factors gcd(F(a,b),H(a,b)), gcd(J(a,b),H(a,b)) are supported at finitely many resultant primes, including coefficients at infinity, and are bounded. Their p-adic valuations are locally constant at every projective rational input where the form pairs do not vanish. Therefore, in an open p-adic neighborhood of the seed at those finitely many primes, these gcd factors (or their ratio in any homogeneous integral normalization) remain constant. In a real neighborhood all six roots remain positive and distinct, and the normalized axis roots remain larger than one. The strict inequality H(S)<H(R) for a same-degree neighbor persists on these neighborhoods: use the identical denominator to compare the two numerators, include the fixed gcd factor, and use real continuity. In the unequal-degree case deg(S)<deg(R), the height inequality holds once H(t) is sufficiently large by the ordinary resultant height bound.

Now keep the specialized rational twist E₁₅₁₉ or E₃₁₆, with its proved rank-one generator G. For each relevant finite prime p, the inverse image of the required p-adic parameter neighborhood contains an open neighborhood of G in E(Qₚ). The compact p-adic elliptic group has open finite-index subgroups arbitrarily close to its identity. Choose a common positive M such that every point [1+jM]G belongs to all these neighborhoods. At the real place the Mordell model y²=x³−432d² has connected real locus, and the multiples of the nontorsion point [M]G are dense on this circle. Hence infinitely many [1+jM]G also lie in the chosen real neighborhood. Their ratios t are infinitely many, because t is a finite-degree nonconstant function. They have unbounded rational height. The associated normalized pivot twists are rational cube rescalings of the fixed rank-one twist. Here the full-group pivot indices grow, while within the cyclic subgroup generated by [1+jM]G the signed indices remain those displayed.

## The missing fourth axis

On each of the four opposite-axis curves of these two examples, apply exactly the rank-two lattice and height argument of missing_corner.md. The finite certificates and exhaustive coefficient bounds are recorded in low_index_missing.log and saturation_seed{8,9}_axis{1,2}.tsv. The two known points on a row gap D=sᵢ³−1 are P=(sᵢ,−1) and Q=(uᵢ,−r). In each case their positive-definite Gram matrix and uniform height lower bound give a full rational-saturation bound, and two independent good reductions at every prime to that bound prove that their span is saturated. The candidate S for a missing axis root x>1 with H(x)≤H(r) must either be independent of P,Q or equal mP+nQ with m²+n²≤2. Direct enumeration with the cube condition on the other row rejects every remaining pair.

| Pivot | Opposite row | Lower bound on least Gram eigenvalue | Upper bound on candidate norm | Largest possible saturation index | Unresolved primes |
|---:|---:|---:|---:|---:|---:|
| 8 | 1 | 776 | 1596 | 507 | 0 |
| 8 | 2 | 740 | 1605 | 515 | 0 |
| 9 | 1 | 1357/2 | 1383 | 443 | 0 |
| 9 | 2 | 678 | 1383 | 443 | 0 |

Thus extending either concrete seed to a full nine-cube grid while retaining that maximum-height pivot requires both opposite-axis curves to have rational rank at least three. These are specific conditional rank lower bounds; the exact ranks of the four curves are unknown here.

## Reproduction

From cube-research/global2 the commands are

    python low_index_seeds.py
    python low_index_missing.py
    LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 256M low_index_ranks.gp

No full-grid example is produced by these families.
