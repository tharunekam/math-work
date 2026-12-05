# Modular distribution and density of the indices in A087597

Let T(n)=n(n+1)/2. For a positive integer z, let D(z) be the number formed from absolute differences of adjacent decimal digits, in their original order. A one-digit number gives zero, as does D(0).

**Theorem.** Fix m coprime to 10, a positive integer d, and residues a modulo d and b modulo m. There exists a positive δ depending on m such that
$$
  \#\{0\le n<N : n\equiv a\pmod d,\ D(T(n))\equiv b\pmod m\}
      = \frac{N}{dm}+O_{m,d}(N^{1-\delta}).
$$
Consequently the indices n with triangular D(T(n)) have natural density zero, including relative to any fixed arithmetic progression. This result allows an infinite sequence of exact solutions of density zero. The registered infinitude question remains open.

The predecessor proved existence of arbitrarily large witnesses for individual congruences. The theorem here gives their limiting frequencies and treats all integer inputs n, including any prescribed progression.

## A finite-range digit statistic

Index decimal positions from zero at the units. Write d_i(x) for digit i of floor(x/8), padding on the left with zeros, and define
$$
  F(x)=\sum_{i\ge0}10^i |d_i(x)-d_{i+1}(x)|.
$$
For y=floor(x/10^i), the digit is floor(y/8) modulo 10. Since 80 divides 10000, its value depends only on y modulo 10000. Each summand therefore uses only the five x-digits in positions i through i+4. For z=floor(x/8)>0 of leading digit b at position j, the extra leading edge gives F(x)=D(z)+b·10^j.

Put e(t)=exp(2πit) and let f(x)=e(hF(x)/m), with 0<h<m. We verify the scalar hypotheses in Definitions 7.1 and 7.2 of Adamczewski, Drmota and Müllner. We work in base 10 throughout.

## Carries

Let b=α+ρ. Compare x=l·10^α+n₁ and x+n₂ with 0≤n₁,n₂<10^α. Their high parts above the lowest α digits are l and either l or l+1. For ρ>4, unless the lowest ρ−4 digits of l are all nines, the digits starting at b−4 are identical before and after addition. The contribution to the difference from all windows starting at b−4 or higher is zero in both the full integers and the integers truncated modulo 10^b. All windows starting lower than b−4 use digits strictly below b and their differences survive truncation exactly. Among 0≤l<10^λ there are at most 10^(λ−ρ+4) exceptions. Enlarging the constant to 10^4 includes ρ≤4. This gives the carry estimate with η=1.

## Uniform contraction for a linear Fourier twist

Fix α, λ and real θ. Average f(u·10^α)e(−uθ) over 0≤u<10^λ. Divide its random digits into floor(λ/7) groups of three free digits followed by four separators, and fix all separators and leftover digits. Each five-digit window meets at most one free group. The conditional phase thus factors into a constant and one function of each group. The linear twist factors in the same way.

Consider a free group starting at position a of x=u·10^α. For a fixed exterior, write x=H·10^(a+3)+V·10^a+L, where V ranges from 0 to 999 and 0≤L<10^a. Choose 0≤t<100 with t≡−125H modulo 100. The four choices
$$
  V=8t+8j,\qquad j\in\{0,1,10,11\}
$$
all lie in the group. Their quotients by eight are
$$
  (125H+t+j)10^a+\lfloor L/8\rfloor.
$$
Thus exactly two designated decimal digits can vary, and their values in the four cases are 00, 01, 10, 11. In the alternating sum F₀₀+F₁₁−F₀₁−F₁₀, the two exterior edges cancel and their common edge gives −2·10^a. At a=0 the missing lower edge contributes zero. The linear twist has zero alternating sum. The possible dependence of t on the chosen exterior is harmless, as the block's conditional factor differs only by a constant phase from the restriction to that exterior.

Let z_j be the corresponding four unit phases. Their multiplicative alternating product has distance at least ε=2sin(π/m) from 1. Indeed m is coprime to 2·10^a and h is nonzero modulo m. If v is the direction of their sum (any unit v when it vanishes), telescoping and Cauchy–Schwarz give
$$
  \varepsilon \le \sum_j|z_j-v|,\qquad
  \varepsilon^2\le 4\sum_j|z_j-v|^2=8(4-|\sum_jz_j|).
$$
The remaining 996 phases have total modulus at most 996. Each sample of one free group therefore contracts the normalized modulus by a factor at most r=1−sin²(π/m)/2000. Taking the product, then averaging the conditioned digits, bounds the full normalized sum by r^floor(λ/7), uniformly in α and θ. Definition 7.2 holds for every allowed shift, with γ(λ)=−floor(λ/7)log₁₀r.

## From squares to the canonical transform

Theorem 8.5 of Adamczewski, Drmota and Müllner now gives a power saving in the sum of f(t²)e(tθ) up to X, uniform in the real twist θ. Its logarithmic factors can be absorbed by decreasing the positive exponent. This invokes a published analytic theorem. It is not a Lean formalization of that theorem.

For t=2n+1 the quotient floor(t²/8) is T(n). Fixing the digit position and leading digit of T(n) partitions n<N into O(log(2N)) intervals because T is increasing. On each interval removing the extra upper edge multiplies f by a constant phase. The condition n≡a mod d becomes t≡2a+1 mod 2d. The finite Fourier expansion of that indicator has total coefficient modulus one. A difference of two prefix sums therefore bounds the contribution on each interval by the same power-saving order. Summation and finite Fourier inversion give the asserted formula. The exceptional index n=0 contributes at most one. For m=1 the formula is immediate.

## The exact local sieve

For an odd prime p≠5 there are (p+1)/2 triangular residues, since y is triangular modulo p precisely when 8y+1 is a square modulo p, zero included. For any finite set of such primes the Chinese remainder theorem and the distribution theorem give the following exact relative density on every progression:
$$
  \prod_p (p+1)/(2p).
$$
Every true solution passes all these tests. The product tends to zero as the number of distinct primes increases. Fixed-modulus estimates suffice because one first takes N to infinity at a fixed finite set of primes. The proof makes no uniform error assertion for a growing product.

For any general modulus M=2^u5^v m with gcd(m,10)=1, put k=max(u,v). For T(n)≥10^k, the lowest k digits of D(T(n)) are determined by T(n) modulo 10^(k+1). This triangular residue is determined by n modulo 2·10^(k+1). Partition a given index progression by its intersection with these finitely many classes. In each intersection the 2,5-part is fixed and the coprime part is uniform. This gives a finite formula for the distribution at every fixed modulus.

## References

- B. Adamczewski, M. Drmota and C. Müllner, “(Logarithmic) densities for automatic sequences along primes and squares,” Transactions of the AMS 375 (2022), 455–499, Definitions 7.1–7.2 and Theorem 8.5. https://doi.org/10.1090/tran/8476
- Canonical problem and the predecessor's existence construction. https://oeis.org/A087597 and https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/RESULTS.md
