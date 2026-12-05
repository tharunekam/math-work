# Farey fractions force deep layers along the standard translation subgroup

Let α=((3+√13)/2)^(1/4) and Q_n=SL₂(ℤ/n)/{±I}. For any integers 0<p<q and k, put r=qk−pn, and choose k modulo n in its standard range. Take the rational matrix M=T^(r/q). For a word W reducing, after choice of projective sign, to T^k, one has

    q(W M⁻¹−I) ≡ 0 mod n.

Indeed q(W−I)−r W E₁₂ reduces to (qk−r)E₁₂=pn E₁₂. This works even when q shares a factor with n. If K=W M⁻¹ is the identity then W=T^(r/q) is integral, and congruence to T^k forces r/q≡k mod n. That would give p/q an integer, a contradiction. Thus K≠I.

The proof of the antipodal theorem applies with q as denominator. Either q(K−I) has nonzero determinant, in which case |tr K|≥n²/q²−2, or K is A T^(nm/q) A⁻¹ for A integral unimodular and nonzero integer m. In the latter case any spelling of W of length L has L≥n/q−|r|/q by projecting the orbit of i onto its real coordinate after A⁻¹. For real s one has |A⁻¹(i+s)−A⁻¹i|≤|s| because each of the two complex denominators has modulus at least one. In the former case |tr(W M⁻¹)|≤(2+|r|/q)α^(L+1). In particular, for every p/q and every integer k as above,

    |t^k| ≥ min{n/q−|k−pn/q|, log_α((n²/q²−2)/(2+|k−pn/q|))−1}.

Both signs in the original group inherit the lower bound. Taking the nearest integer to pn/q yields distance at least 2 log_α(n/q)−O(1) whenever n/q is sufficiently large, uniformly in all reduced fractions p/q. The choice p/q=1/2 recovers the single antipodal result for both parities in one formula.

## The population along one cyclic subgroup

For fixed 1/log α<c<2/log α, put d=⌊c log n⌋ and H=n^(2−c log α). At least C(c)H log H distinct standard translations t^k in Q_n have distance ≥d for all sufficiently large n. This counts points in the single cyclic group ⟨t⟩ of order n, including both directions. The logarithm improves the mere count of nearest integers of a bounded-denominator Farey net.

To prove it, fix a sufficiently small absolute κ>0 depending only on α, for example κ=1/(100α). For reduced p/q, 2≤q≤√(κH/4), consider integers

    |k−pn/q| ≤ κ H/q².

The interval radius is at least four, so it contains at least κH/q² integers. Since H=o(n), these are all interior to [0,n]. The linear lower bound n/q−κH/q² exceeds d uniformly for such q: it is at least n/(2q), while q≤√H=o(√n). In the logarithmic alternative, q²(2+|k−pn/q|)≤2q²+κH≤2κH and n²−2q²≥n²/2. The displayed lower bound is therefore at least d. Every integer in every interval contributes.

Summed with multiplicity, the intervals contain ≫H log H integers. Indeed Σ_{2≤q≤Q} φ(q)/q² ≫ log Q. An elementary proof partitions into shells: at least K²/4 coprime pairs lie in [1,K]² by the square-divisor union bound, so at least (K²/4−1)/2 reduced fractions p/q occur with 0<p<q≤K. Subtract the trivial count of all pairs up to K/4, at most K²/32, to get ≫K² reduced fractions with K/4<q≤K. Each such shell contributes a fixed positive amount to the weighted sum.

The multiplicity of an integer k is bounded by a constant depending on c. For two distinct contributing reduced fractions with q≤q′, the spacing ≥1/(qq′) gives

    n/(qq′) ≤ κH/q²+κH/q′² ≤ 2κH/q²,

hence q′/q≥n/(2κH). As q≤√H, the number of denominators in such a chain is at most 1+log(√H)/log(n/(2κH)), bounded for this fixed c. Fractions of the same denominator cannot share k when n is large. This proves the count of distinct elements.

For c<1/log α one has the simpler complementary fact that every translation except O(log n) has distance ≥c log n: a short integral lift with lower-left entry nonzero has norm at least n, whereas a triangular integral lift is projectively a pure T-power, whose length is the absolute exponent. These bounds concern the distance profile of the distinguished translation subgroup and do not settle global successive sphere differences.
