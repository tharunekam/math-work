# A decimal divisibility obstruction to triangular preimages of polynomial outputs

Write D for the decimal adjacent-absolute-difference map and T(n)=n(n+1)/2. Let Q(X)=Σ q_i X^i be a polynomial with nonnegative integer coefficients, Q(0)=0 and degree d. Suppose Q has at least two nonzero coefficients and 20 does not divide its leading coefficient q_d. There are only finitely many triangular inputs m for which D(m)=Q(10^k) for some nonnegative integer k. The input length and the triangular index of m are unrestricted.

This proof uses the [W53 inverse rigidity theorem](https://github.com/tharunekam/math-work/blob/e707a3b88ac51052a0e0d687261167b80a5f4feb/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/inversion/DECIMAL_INVERSE_RIGIDITY.md), a paper argument invoking the p-adic Subspace Theorem. The following algebraic obstruction applies simultaneously to every digit path and every admissible head length in that result.

## Proof

An infinite set of inputs would give a rational polynomial P of degree h, a leading input digit a∈{1,…,9}, an integer b and a signed digit polynomial B with

    P(X)² = 8a·10^b X^(2h) + B(X),     d ≤ 2h ≤ 2d.

As Q(0)=0, B(0)=9−8u for an input units digit u∈{0,…,9}. A rational square here must be 1 or 9, so p₀=P(0) is one of ±1 or ±3. For i>0 the coefficient B_i is 80 times a signed positional sum of the decimal digits of q_i: B_i=80 M_i with M_i=Σ_j ε_j d_j 10^j, where q_i=Σ_j d_j 10^j and ε_j∈{−1,1}. For every sign choice, 20 divides M_i exactly when 20 divides q_i. Indeed, 10 divides M_i precisely when the units digit is zero. In that case the parity of M_i/10 is the parity of the tens digit, independent of its sign. Thus 20∤q_i implies 1600∤B_i.

Write P=Σ p_i X^i and let R=ℤ[1/3], the rationals whose denominators are powers of 3. For each 1≤i≤h,

    2p₀p_i = B_i − Σ_(t=1)^(i−1) p_t p_(i−t).

Induction gives p_i∈40R: B_i is in 80R, the sum is in 1600R, and 1/p₀∈R. For h<i<2h the square coefficient of degree i is a sum of products of two nonconstant coefficients. Thus B_i∈1600R. Since B_i is an integer and gcd(3,1600)=1, it is divisible by 1600 in the ordinary integers. Necessarily 20 divides q_i at every such interior exponent.

* If d/2<h<d, apply this last conclusion at i=d.
* If h=d/2, use the leading digit and the input length as well. Write t=floor(log₁₀(q_d)). For large k the output has dk+t+1 digits. An input must have at least one further digit, so its length 2hk+b gives b≥t+2. In particular b≥2. The top coefficient identity and p_h∈40R imply 1600 divides B_d+8a·10^b in ℤ. Thus M_d+a·10^(b−1) is divisible by 20. When q_d has a single digit the last summand is divisible by 10, whereas M_d=±q_d is not. When q_d has two or more digits, b≥3 and the last summand is divisible by 20, forcing 20|M_d and hence 20|q_d. Both alternatives contradict the hypotheses.
* If h=d, remove the leading term from P and write P=p_d X^d+R₀. The polynomial R₀ has a nonzero constant. If deg R₀=s>0, the coefficient at d+s in the square is 2p_d·lc(R₀)≠0, since 2s<d+s<2d. On the right the same coefficient is zero. Hence R₀ is constant. The square has no interior coefficient. But Q has a nonzero coefficient at some 0<i<d, and its signed decimal sum M_i is nonzero: the highest nonzero digit contributes more in absolute value than the entire lower tail. This contradiction eliminates h=d.

These alternatives exhaust h. This is a finiteness theorem for each fixed Q. Its proof gives no numerical cutoff for exceptional solutions.

## Consequence for positive constructions

Let S be any nonconstant polynomial with nonnegative integer coefficients, zero constant, and leading coefficient c. Its triangular target Q=T(2S)=2S²+S always has at least two nonzero coefficients: its lowest exponent comes from S and its highest comes from 2S². The leading coefficient is 2c², which is divisible by 20 exactly when 10 divides c. Thus **whenever 10∤c**, only finitely many triangular inputs have output T(2S(10^k)) as k varies. The condition on c is independent of the number, degrees, values or collisions of the remaining coefficients.

In particular this covers S(X)=Σ_(i∈E) X^i for **every** fixed nonempty finite set of distinct positive exponents. When pair sums are distinct and disjoint from E, these triangular targets always admit unrestricted decimal preimages by a digit walk with steps 1, 2 and 4. The present theorem proves finiteness when the preimage must also be triangular. It strengthens finite parameter searches to arbitrarily large degrees, coefficients and numbers of terms.

It also covers every monomial index family j=2c·10^(tk), even when 10 divides c. Write c=c₀10^v with 10∤c₀; the indices form a subsequence of j=2c₀·10^n for n≥0. This use of monomials concerns the index S. The main theorem itself requires a nonmonomial output Q. Indeed Q(X)=18X is a monomial with genuine triangular preimages for every X=10^k, as proved in [the checked one-digit construction](../formal-near/OneDigit.lean).

Consequently, in any putative infinite family of exact inputs constructed from the unweighted exponent sets E, the normalized pattern must vary beyond finitely many fixed templates. The result leaves such varying families open.
