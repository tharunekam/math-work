# Two-row uniform content estimate and exact one-group complete palette

Research only. Further work on CONTENT.md, not a root proof.

## All g>=2, k>=2, uniform in the number and size of prime blocks

The preceding g->infinity estimate leaves a possible regime of bounded g with k->infinity. It can be closed by a two-row estimate, uniformly in the affine residue c and the integer step R with gcd(c,R)=1.

Let z1,z2 be independent uniform Gaussian digits from [0,k-1]^2, and consider c+R*z1,c+R*z2. A common nonunit divisor w must be coprime to R, by integer Bezout for c,R. If z1 != z2, then w divides z1-z2, hence 2<=q=N(w)<=2(k-1)^2. It is enough to count nonunit associate classes, represented uniquely by a+bi with a>=1,b>=0, excluding 1. For each candidate w coprime to R, the admissible z are one residue coset modulo w.

For q<=L, the maximum fraction of grid digits in a coset is at most (1+L/k)^2/q. In fact q belongs to the ideal (w); a q by q square has exactly q digits in each coset since the Gaussian multiplication lattice has determinant q, and covering the k by k square by ceil(k/q)^2 such blocks gives this bound. The squared fractions summed over all nonunit associate classes have limiting bound
sum_{a>=2} a^(-4) + sum_{a,b>=1}(a^2+b^2)^(-2)
 <= 5/48 + (1/4)*(7/4)^2 = 167/192.
Here use a^2+b^2>=2ab and the integral bounds sum_{a>=1}a^(-2)<=7/4 and sum_{a>=2}a^(-4)<=5/48.

For q>L use the geometric occupancy bound 8/q from CONTENT.md (only q<=2(k-1)^2 matter). The number of associate representatives of norm <=X is <=2X for X>=1, by containment in the first-quadrant square. Dyadic summation bounds sum_{q>L} q^(-2) over the representatives by 8/L, hence the corresponding probability by 512/L. The all-equal event z1=z2 has probability 1/k^2.

Take L=2^16 and k>=2^23=128L. The total probability of nonunit common content of the two rows is bounded above by
(129/128)^4*(167/192) + 1/128 + 1/k^2
 <= (17/16)*(167/192) + 1/128 + 1/1024 < 15/16.
(The last inequality is 2866/3072 < 2880/3072.) Thus at least 1/16 of all targets at the distinguished pin in each tag have normalized unit content, no matter how many extra rows are present. For 2<=k<2^23 choose the first two digits exactly 0 and 1, with probability k^(-4). Those two affine entries have unit Gaussian gcd because their difference is R and gcd(c,R)=1. All further rows preserve that property. This gives an absolute uniform fraction at least 2^(-92) for every k>=2 and g>=2. Exact Gram decoding and support disjointness then prove
K >= 2^(-95) n.
For k>=2^23 the stronger K>=n/128 follows; the earlier exponentially good g-bound is much better for large g. This closes the entire full paired-tag family under the stated Gram-separation and exact support conditions, not just its g->infinity regime. Arbitrary sparse tag-dependent local masks, one-row families and nonseparated numerical weights are not covered.

## Exact complete palette for one group, h=1

Let the two slots be nontrivial odd coprime products P,R, T=PR, with the external moduli as in CONTENT.md. Write L=2k-1. The four CRT tag residues are 0,1,a,b, with a=0 mod P, a=1 mod R and b=1 mod P, b=0 mod R. The least positive representatives satisfy a+b=T+1. The A tags are 0,1, B tags a,b. Consider the support class matching P. Up to global negation, its two pairs of tags give difference words with entries
a+T(x_i+i y_i), x_i,y_i in I=[-(k-1),k-1],
or a+T(x_i+i y_i), x_i in I-1, y_i in I.
Each entire box is attained: local digit differences range independently over I in both coordinates. Their union has size 2 L^(2g) - (L(L-1))^g. It is invariant under global conjugation, with 2 L^g-(L-1)^g fixed words.

Normalize by P, so the entries are c+R(x_i+i y_i), c=a/P and gcd(c,R)=1. If R>L, equality of the Gram diagonals, reduced modulo R^2, implies 2c(x_i-x_i')=0 mod R. Since R is odd and the total span of the two real coefficient intervals is L<R, this forces x_i=x_i'. The remaining diagonal and off-diagonal equalities force all y_i y_j=y_i' y_j', including i=j. A nonzero y_i fixes a common sign for the entire vertical vector, and the all-zero vector has only itself. Thus exactly global conjugation, and no further scalar label collisions, remain inside this support class. The other support class has the identical count, with P and R swapped. The exact actual complete palette, when min(P,R)>L, is therefore
K = 2 L^(2g) - (L(L-1))^g + 2 L^g - (L-1)^g.
Without the strict inequality this expression is still an upper bound, not an equality claim. This explains the three extra coincidences in the tested k=3,P=5 case (881 actual versus the upper bound 884). Both strict cases match exactly (1288 and 11972).

For any h>=1, take just the A-zero tag (all its k^(2g) local words) paired with each B tag. These supports are disjoint. If every complementary product R=T/D>2(k-1), diagonal recovery inside the single unshifted I box yields exactly (L^(2g)+L^g)/2 labels for each of those pairs. Hence K >= 2^(h-1)(L^(2g)+L^g). This is a much stronger exponential bound than the uniform content argument in that parameter range.

## Review
Separate Python/SymPy reconstruction uses explicit observed prime blocks, independent CRT inverses, expanded dot-product norms, and a library Gaussian-integer gcd. It verifies all 12 configurations (963224 full ordered mixed edges, 1743376 designated-prime checks), every full spectrum is primitive, and all 12 satisfy the strict radius/Q<1/10 condition. The first pin is injective in every bilateral tag construction and control. The four comparison controls keep the same moduli and local quotas; endpoint radii are not matched. The two strict formula cases agree exactly and the boundary case has three genuine additional Gram coincidences.

Ordinary proofs were reviewed by the same worker; separate arithmetic implementation is not independent human review. No new Lean compilation is claimed; the candidate interfaces are isolated and not inserted into the active owner's aggregate. The new proof establishes a restricted obstruction and no exact-root submission is eligible.
