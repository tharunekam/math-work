# Pins having two field-independent coordinates

Use the notation of two-field-coordinate-planes.md. Suppose that 1,p₀,p₁ are linearly independent over K for some site p of A. For x,y in the primary copy K²,

$$
 |p-x|^2-|p-y|^2 =
 (|x|^2-|y|^2)-2(x₀-y₀)p₀-2(x₁-y₁)p₁.
$$

If this difference lies in K, independence implies x=y. Thus all distances from p to the b primary sites are distinct and at most one of their squares lies in K.

If the secondary squared scale λ belongs to K, every remaining pinned distance is rare, giving R≥b−1. When λ is outside the K-span V of 1,p₀,p₁, two pin squares in λK would differ by an element of V∩λK={0}. Hence at most one site has its square in λK and R≥b−2. For arbitrary λ outside K, the exceptional pin squares in λK come from a single circle by the earlier argument, giving R≥b−h−1. In particular if b≥n/2 then liminf R/n≥1/2 along any sequence with such a pin. If R/n≤1/2−ε along a subsequence, the exceptional circle contains at least εn−1 sites; the positive-density circle estimate then contradicts this.

More generally, suppose the secondary plane has the complex equation z=a+ib+(c+id)(u+iv) for u,v∈K. In the K-vector space W=R/K denote the classes of a,b,c,d by the same letters. A point of this plane fails the independence hypothesis precisely when the wedge of its two coordinates in Λ²W vanishes. Expanding gives

$$
 a\wedge b +(a\wedge d+c\wedge b)u +(a\wedge c-d\wedge b)v
 +(c\wedge d)(u^2+v^2)=0.
$$

If this vector polynomial has a nonzero coefficient, apply a K-linear functional on Λ²W that is nonzero on one such coefficient. Every exceptional parameter then lies on one affine line, a point, the empty set or one circle. Similarity preserves these loci.

All four wedge coefficients vanish precisely when the classes of a,b,c,d span dimension at most one over K. Indeed if c=d=0 in W use a∧b=0. Otherwise write c=Cg, d=Dg with C,D∈K, not both zero, by c∧d=0. The vanishing linear coefficients say that Da−Cb and Ca+Db are both in Kg. The determinant C²+D² is nonzero in the real field K, so a,b∈Kg as well. The reverse implication is immediate. Thus the genuine exceptional case occurs when all four real translation and multiplier coordinates lie in a common two-dimensional space K+Kθ.

For pairs of planes outside this exceptional two-dimensional case, the rare-distance liminf is at least 1/2 without requiring a full-rank pin in the actual site set. When no actual full-rank pin occurs, all secondary sites lie on the one line or circle just described. If these occupy a positive fraction a subsequence is settled by the dense-line/circle estimates. If the secondary occupancy is o(n), b=n−o(n). The original two-copy inequality R≥(b−ℓ−h)/2 then gives the same conclusion, since a positive-density exceptional line or circle supplies the bound directly. This presumes A is genuinely supported on both planes, as in the original result, so that there is an outside pin. Both asymptotic conclusions use the separate incidence estimates in line-gap-count.md and positive-circle-sharp.md.
