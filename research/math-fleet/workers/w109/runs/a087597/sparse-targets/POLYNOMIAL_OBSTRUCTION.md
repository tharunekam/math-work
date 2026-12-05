# A decimal divisibility obstruction to triangular preimages of polynomial outputs

Write D for the decimal adjacent-absolute-difference map and T(n)=n(n+1)/2. Let Q(X)=Σ q_i X^i be a polynomial with nonnegative integer coefficients, Q(0)=0 and degree d. Suppose 20∤q_d and 20∤q_e for some exponent d/2<e<d. There are only finitely many triangular inputs m for which D(m)=Q(10^k) for some nonnegative integer k. The input length and the triangular index of m are unrestricted.

This proof uses the [W53 inverse rigidity theorem](https://github.com/tharunekam/math-work/blob/e707a3b88ac51052a0e0d687261167b80a5f4feb/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/inversion/DECIMAL_INVERSE_RIGIDITY.md), a paper argument invoking the p-adic Subspace Theorem. The following algebraic obstruction applies simultaneously to every digit path and every admissible head length in that result.

## Proof

An infinite set of inputs would give a rational polynomial P of degree h, a leading input digit a∈{1,…,9}, an integer b and a signed digit polynomial B with

    P(X)² = 8a·10^b X^(2h) + B(X),     d ≤ 2h ≤ 2d.

As Q(0)=0, B(0)=9−8u for an input units digit u∈{0,…,9}. A rational square here must be 1 or 9, so p₀=P(0) is one of ±1 or ±3. For i>0 the coefficient B_i is 80 times a signed positional sum of the decimal digits of q_i: B_i=80 M_i with M_i=Σ_j ε_j d_j 10^j, where q_i=Σ_j d_j 10^j and ε_j∈{−1,1}. For every sign choice, 20 divides M_i exactly when 20 divides q_i. Indeed, 10 divides M_i precisely when the units digit is zero. In that case the parity of M_i/10 is the parity of the tens digit, independent of its sign. Thus 20∤q_i implies 1600∤B_i.

Write P=Σ p_i X^i and let R=ℤ[1/3], the rationals whose denominators are powers of 3. For each 1≤i≤h,

    2p₀p_i = B_i − Σ_(t=1)^(i−1) p_t p_(i−t).

Induction gives p_i∈40R: B_i is in 80R, the sum is in 1600R, and 1/p₀∈R. For h<i<2h the square coefficient of degree i is a sum of products of two nonconstant coefficients. Thus B_i∈1600R. Since B_i is an integer and gcd(3,1600)=1, it is divisible by 1600 in the ordinary integers. Necessarily 20 divides q_i at every such interior exponent.

* If d/2<h<d, apply this last conclusion at i=d.
* If h=d/2, apply it at the given e instead.
* If h=d, remove the leading term from P and write P=p_d X^d+R₀. The polynomial R₀ has a nonzero constant. If deg R₀=s>0, the coefficient at d+s in the square is 2p_d·lc(R₀)≠0, since 2s<d+s<2d. On the right the same coefficient is zero. Hence R₀ is constant. The square then has no coefficient at e, contradicting 1600∤B_e.

These alternatives exhaust h. This is a finiteness theorem for each fixed Q. Its proof gives no numerical cutoff for exceptional solutions.

## Consequence for positive constructions

Let S(X) be any polynomial with nonnegative integer coefficients, zero constant and degree m. Suppose its leading coefficient c_m is prime to 5 and there is at least one further positive exponent j with 5∤c_j. Take the largest such j<m. Then T(2S)=2S²+S has degree 2m and coefficient 2c_m² at its top. In degree m+j its coefficient is 4c_m c_j modulo 5: every other contributing pair uses a coefficient of exponent strictly between j and m, divisible by 5, and the linear summand has lower degree. Both coefficients are units at 5. The theorem shows that only finitely many triangular inputs have output T(2S(10^k)) as k varies.

Another consequence uses the prime 2. If 10 does not divide c_m and c_j is odd at some m/2<j<m, then 20 does not divide q_(2m)=2c_m², and q_(2j) is 2 modulo 4. In degree 2j>m the off-diagonal terms are multiples of four and the only diagonal term is 2c_j². These coefficients violate the same divisibility-by-20 condition, even when both weights are multiples of five.

In particular this covers S(X)=Σ_(i∈E) X^i for **every** finite set E of at least two distinct positive exponents, even with overlapping pair sums. When pair sums are distinct and disjoint from E, these triangular targets always admit unrestricted decimal preimages by a digit walk with steps 1, 2 and 4. The present theorem proves finiteness when the preimage must also be triangular. It strengthens finite parameter searches to all degrees, all numbers of terms and the indicated unrestricted coefficients.

The remaining singleton S=X^t also has only finitely many triangular preimages. Here d=2t, B_t=±80 and B_(2t)=±160. The cases h=d and d/2<h<d fail as above, using B_t≠0 to exclude h=d. For h=t the coefficient recursion forces P=p₀+p_t X^t and p_t=±40/p₀. The head condition becomes a·10^b=(1600/p₀²±160)/8. For p₀²=1 the possibilities are 180 and 220; for p₀²=9 they are 20/9 and 380/9. None is a single digit times an integral power of ten. This case was already included in W53's finite searches.

Consequently, in any putative infinite family of exact inputs constructed from the unweighted exponent sets E, the normalized pattern must vary beyond finitely many fixed templates. The result leaves such varying families open.
