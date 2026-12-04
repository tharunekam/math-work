# The three ordinary Fermat groups for the rank-26 pair-sum classes

Let d be one of 1144421889, 349043376293530 and 137006962414679910. The seven, nine and ten listed rational points come from Elkies and Rogers, *Elliptic curves x³+y³=k of high rank*, section 5, arXiv:math/0403116. The published minimal weighted coordinates are converted to X=4x, Y=8y+4 for odd d and X=4x,Y=8y for even d; these satisfy Y²=X³+16d². The order-three point is T=(0,4d). The good primes 11,17 bound the rational torsion order by six, as cubing is bijective and their point counts are 12,18. A point of order two is impossible at an odd prime dividing the squarefree d. Thus T gives all torsion. The ordinary model is y²=x³−432d².

The 3-isogeny Selmer certificates from root/fixed_ratio_selmer.py give rank upper bounds 7,9,10. The uniform lower bound and finite reduction certificates below show that the listed points generate each weighted group modulo torsion.

## The weighted height and index bounds

Write H(P)=lim 4^(−n)h(x(2ⁿP)), with x=X/4 and h the logarithmic projective height on the rational line. The homogeneous duplication numerator and denominator are

    δ_d(a,b) = (a⁴−2d²ab³, 4a³b+d²b⁴).

For p|d and reduced a,b, the gcd of these two outputs has exact p-adic order 2 when p|a and zero otherwise. The same condition holds after removing the gcd and doubling again. This includes p=2 for an even squarefree d: when a is even and b odd the second output has valuation 2 and the first at least 4. Away from 3d no common prime occurs. If 3 does not divide d, any common power of 3 has exponent at most two: with a,b units, the linear combination 4(a³−2d²b³)−(4a³+d²b³)=−9d²b³ has valuation two. Otherwise no common power of 3 occurs.

The archimedean estimate for the exact same quartics is proved in ../rank11/saturation.md. Put g=gcd(a,d) and e=9 if 3 does not divide d, and e=1 otherwise. Telescoping with that estimate gives

    (1/3)log(max(|a|³,d²b³)/(32g²e)) ≤ H(P)
       ≤ (1/3)log(5max(|a|³,d²b³)/g²).

Consequently H(P) is at least (2/3)Σ log p over p|d with p∤a, minus log(32e)/3. For each p|d, at least one of P,P±T has abscissa numerator prime to p. For odd p this follows from the short-model translation formulas in ../rank11/saturation.md. For p=2 on the even twists, use the model y²=x³+(d/2)² and put k=v₂(x)>0. Then y,d/2 are odd. The orders of y−d/2 and y+d/2 are 1 and 3k−1 since their product is x³ and their difference has order one. The translated abscissas are −d(y−d/2)/x² and d(y+d/2)/x². Their orders are 2−2k and k. At least one is nonpositive. Averaging the lower bounds over the torsion translates yields H(P) ≥ (2/9)log d − log(32e)/3 on the full nontorsion group.

saturation_bounds.py uses four exact rational duplications on each published point and pair sum, encloses logarithms by integer binary exponents and bounds for log 2, and polarizes. The midpoint matrix plus or minus r times the maximum entry error on the diagonal bounds the true Gram matrix in the quadratic-form order. The lower matrix is positive definite by its leading principal minors. The upper determinant bounds the lattice covolume. Packing open balls of radius one half of the square root of the lower norm bound gives the following integer index caps. Rational arithmetic uses π>3 in the unit-ball volumes.

| Rank | Squared norm strictly greater than | Covolume less than | Index at most |
|---:|---:|---:|---:|
| 7 | 3.46573 | 491 | 197 |
| 9 | 5.31412 | 12,372 | 1,256 |
| 10 | 7.47058 | 27,230 | 591 |

For each possible prime index ℓ≠3, nonthree.cpp exhibits r independent reduction rows modulo ℓ. It uses good primes q≡2 mod 3 at which ℓ divides q+1 exactly once and computes point reductions, their (q+1)/ℓ multiples, and discrete logs on the resulting cyclic subgroup. The 308, 1,827 and 1,060 finite rows cover all three index caps. The torsion T contributes zero in these quotients. At ℓ=3, three.py uses cubic-descent valuations and good finite-field projections of the published points together with T. Its square matrices have nonzero determinant modulo three. This excludes every remaining index prime.

## Inversion of the dual isogeny

The kernel of the weighted cubic character α(P)=[Y+4d] is the image of the dual isogeny from the ordinary curve. The standard special value at T is represented by 8d. For each computed kernel generator, both Y+4d and Y−4d are rational cubes; write their cube roots r,s with rs=X. Its explicit preimage has coordinates 24d/(r−s), 36d(r+s)/(r−s). bases.py verifies both its ordinary equation and the dual map exactly. The rational dual kernel is trivial, because its nonidentity geometric points have ordinate ±12d√−3. The projected character kernels have respective integral determinants 81,729,2187 in free coordinates, with uniquely determined T coordinate. Thus the displayed ordinary bases generate the full groups, and each extends the older forward image by index 27.
