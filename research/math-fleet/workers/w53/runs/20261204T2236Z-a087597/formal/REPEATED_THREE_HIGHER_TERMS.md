# Unrestricted length bound for the repeated-three output

Retain Q=T((10^k−1)/3) and the notation in REPEATED_THREE_REVIEW.md. Thus every positive triangular input m=T(n) with D(m)=Q satisfies

    Y²=A U²+B X²+O(X),
    Y=2n+1, X=10^k, U=10^s, L=2s+r,
    A=8a10^r/9, B=40σ/99,

where a is the input's leading digit, r∈{0,1}, and σ∈{−1,1} is determined by a.

**Theorem.** For every ε>0 there are only finitely many solutions with L≥(28/13+ε)k. In any of the fifteen leading-digit phases for which √A is irrational, there are only finitely many solutions with L≥(2+ε)k. Both assertions allow unrestricted natural indices n. Neither gives an effective last k.

## S-unit approximation

For integer N≥1 put R=X²/U² and M_i=U R^i for 0≤i≤N. Suppose along an infinite subsequence

    L≥(4(N+1)/(2N+1)+ε)k.

Use the known finiteness for fixed output to let k tend to infinity; fix a and r. Then R→0. Write α=√A and

    b_i=α·binom(1/2,i)·(B/A)^i.

Separating the effect of the O(X) remainder of the squared identity from the Taylor expansion about A gives

    Y=Σ_{i=0}^N b_i M_i + O_N(X/U + X^(2N+2)/U^(2N+1)).

The error is O(exp(−η_N(k+s))) for a positive η_N depending on ε,N. Indeed s/k is eventually bounded below by 2(N+1)/(2N+1) plus a fixed positive amount. Both exponents k−s and (2N+2)k−(2N+1)s are negative by fixed proportions of k+s. No upper estimate on L is needed.

Apply Schlickewei's Subspace Theorem to (Y,M_0,…,M_N). At ∞ replace the Y-coordinate by the error form Y−Σ b_i M_i. At 2 and 5 keep the coordinate forms. The monomial coordinates have product of absolute values 1 over ∞,2,5. Since Y is an integer, the complete product of the form values is bounded by the real error. The rational S-integral tuple can be scaled to a primitive integer tuple by a {2,5}-unit, without changing this product. The primitive height is at most exp(C_N(k+s)); the denominator-clearing multiplier and all raw coordinates satisfy the same kind of bound. The error therefore saves a fixed positive power of the height. The theorem yields a rational relation on an infinite subsequence. A relation among just the monomials would give a nonzero rational polynomial vanishing at infinitely many R→0, after division by U. Consequently there are fixed rational c_i with

    Y=Σ_{i=0}^N c_i M_i.

Dividing by U and taking the limit proves c_0=α. Thus no such infinite subsequence exists in an irrational phase. For any prescribed gap δ>0 above L/k=2 choose N large enough that 4(N+1)/(2N+1)<2+δ, and apply this argument with the remaining positive margin. This proves the irrational-phase assertion.

## Rational phases and 11-adic integrality

Pass to a further subsequence on which each integer exponent of ten in M_i is bounded below or tends to −∞. The former indices form a nonempty initial segment 0,…,J since M_(i+1)/M_i=R→0. The combination of Y and all c_i M_i for i≤J belongs to a fixed discrete additive subgroup of the rationals, because Y is integral, the denominators of the c_i are fixed, and the powers of ten here have bounded denominators. The remaining sum tends to zero. It is therefore exactly zero eventually. Equivalently, the terms with i>J can be removed from the rational relation (indeed the associated rational polynomial in R vanishes).

Comparing this relation with the Taylor formula in increasing order i≤J shows c_i=b_i. At step i, divide by M_i after cancelling earlier terms. Higher terms vanish in the limit because their ratio to M_i is a positive power of R. The absolute approximation error tends to zero and M_i is bounded below, so it also disappears. If J=0, the relation Y=αU contradicts the nonzero BX²+O(X) term in the squared identity.

Now choose N=6. The coefficients binom(1/2,i), i=0,…,6, are respectively

    1, 1/2, −1/8, 1/16, −5/128, 7/256, −21/1024.

Each is an 11-adic unit. The now rational α is an 11-adic unit, since 1≤a≤9. The ratio B/A has valuation −1 at 11. Hence v₁₁(b_i M_i)=−i: the monomials are powers of ten. The sum over 0,…,J with J≥1 has a unique term of minimum valuation, namely −J. Such a sum cannot be the integer Y. This proves the bound 28/13. Lower orders yield the corresponding weaker bounds, including 8/3 when N=1.

At order seven the binomial coefficient 33/2048 has positive valuation at eleven. The strict valuation ordering used above no longer follows. This argument alone gives no all-rational-phase extension to the limiting bound 2, and it does not exclude surviving lengths arbitrarily close to 2k.

Reference for the exact product form on primitive integer vectors: J.-H. Evertse, *The p-adic Subspace Theorem*, Theorem 1.1, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf. The decimal estimate and the separate elementary fixed-polynomial exclusion are in the companion review.
