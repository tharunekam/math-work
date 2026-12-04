# Repeated-three output indices and triangular input lengths

Let X=10^k, j=(X−1)/3 and Q=T(j)=(X²+X−2)/18. Write D for adjacent decimal differences and suppose D(m)=Q with m=T(n)>0. Let L be the length of m, a its leading digit and Y=2n+1. The following conclusions concern this prescribed output sequence.

## Decimal estimate

The digits of Q, in reading order, are k−1 copies of 5, then 6, then k−1 copies of 1. This includes Q=6 for k=1. Consequently L≥2k. Its first L−2k+1 input digits are all a. Each succeeding difference digit 5 forces the unique alternating partner of a, namely a+5σ, with σ=+1 for a≤4 and σ=−1 for a≥5. The prescribed 6 may make some branches impossible but is not needed for an upper estimate. Compare m with the L-digit repdigit a. Within the next k−1 positions its deviations from that repdigit are exactly 5σ at powers 2k−2, 2k−4, … down to exponent at least k; the other deviations there vanish. The lower k input digits contribute at most 10^k in absolute value to the difference. The tail of the geometric sum omitted below exponent k is O(10^k). Hence uniformly, including arbitrary leading plateaux,

    m=(a/9)10^L+(5σ/99)X²+O(X).
    Y²=(8a/9)10^L+B X²+O(X),     B=40σ/99.

Here and below the implied constants are independent of k and L.

## Independent elementary exclusion of all fixed rational-polynomial input indices

Fix P∈Q[X] of degree d≥1. Suppose n=P(10^k) is a natural index on infinitely many distinct k with the required D. Since T(P(X)) has positive leading coefficient and degree 2d, L−2dk is bounded. Pass to an infinite subsequence fixing a and c=L−2dk. This avoids a decimal-power boundary issue even if the leading coefficient of T(P(X)) is itself a power of ten. Set Y(X)=2P(X)+1, with leading coefficient u. For d=1 the leading square coefficient would be

    u²=8a·10^c/9+40σ/99.

The first summand is 11-integral and the second has 11-adic valuation −1. A rational square cannot have that valuation. When d≥2 the leading term gives u²=8a·10^c/9, an 11-adic unit. The polynomial (Y−uX^d)(Y+uX^d) now equals B X²+O(X) on the subsequence, so it is nonzero of degree exactly two. Its degree is at least d. Thus d=2 and Y=uX²+v with 2uv=B, giving v₁₁(v)=−1. For every k, u·10^(2k) is 11-integral, hence Y(10^k) cannot be an integer. This proves finiteness per fixed P without an effective final k. Constant indices have bounded output and cannot yield infinite k either.

## First bound without assuming the index is polynomial

For every ε>0 there are only finitely many solutions with L≥(8/3+ε)k. In particular this is an all-index bound, beyond the fixed-P exclusion.

Write L=2s+r, r∈{0,1}, and U=10^s. Fix r,a along a hypothetical infinite subsequence. Put A=8a·10^r/9, α=√A>0, β=B/(2α). The decimal estimate and Taylor's formula on a compact interval about A imply

    |Y−αU−βX²/U| ≪ X/U + X⁴/U³.

When L≥(8/3+ε)k both terms are at most exp(−η(k+s)) for a fixed η>0 at large k. For instance, s≥(4/3+ε/3)k eventually, and 4k−3s is then at most a negative constant times k+s. The vector (Y,U,X²/U) is rational and integral outside S={2,5}. At the real place use the forms Y−αU−βX²/U and the two monomial coordinates; at 2 and 5 use all coordinate forms. The monomials are S-units and Y is integral, so the product of the form values is bounded by the approximation error. The height is at most exp(C(k+s)). To use the primitive-integer formulation, clear denominators and remove common factors: the scaling is an S-unit since every monomial is a power of ten. This does not alter the product over the places ∞,2,5. The p-adic Subspace Theorem places these points in finitely many proper rational subspaces. For the exact product formulation see J.-H. Evertse, Theorem 1.1 (r=n), https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf.

On an infinite subspace a relation without Y would make U²/X² constant, impossible in this range. Thus Y=cU+eX²/U with c,e rational on an infinite subsequence. Dividing by U first gives c=α. Dividing the remaining approximation error by X²/U gives O(1/X+X²/U²)=o(1), and so e=β. Rational α is an 11-adic unit because a∈{1,…,9}. Therefore β has valuation −1. The two monomials U and X²/U are 11-adic units even when the latter is nonintegral at 2 or 5. Consequently cU+eX²/U has valuation −1, contradicting integrality of Y.

For fixed k the interval bound on possible lengths need not be invoked here: the earlier fixed-output Mordell argument gives finitely many triangular inputs for Q(10^k). Hence an infinite family in any of these arguments must have k→∞.
