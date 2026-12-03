# Distinct ratios force distinct prime witnesses under large common powers

Let \(B\) be a fixed finite set of at least two distinct positive rationals. Write \(R=\{x/y:x,y\in B,\ x>y\}\). For every sufficiently large positive integer \(t\), any common positive rational scaling of \(\{x^t:x\in B\}\) to an integer set has at least \(|R|\) supporting primes. In particular this lower bound is at least \(|B|-1\), and equals \(\binom{|B|}{2}\) when all quotients above one are different. There is no rank or doubling assumption on the bases.

For each \(r\in R\) consider its nonzero vector of rational-prime valuations. Divide this vector by the gcd of the absolute values of its nonzero entries. The positive rational with the resulting primitive vector of valuations is denoted \(q_r\). Then \(r=q_r^{d_r}\) for an integer \(d_r\ge1\), and \(q_r>1\). Two commensurable ratios in \(R\) have the same \(q_r\). Write \(q_r=u/v\) in lowest terms with \(u>v\ge1\) and define

\[
 F_r(t)=\Phi_{2d_r}(u^t,v^t),
\]

where \(\Phi_j(X,Y)\) is the homogeneous cyclotomic polynomial. This positive integer divides \(u^{td_r}+v^{td_r}\), the primitive sum of the two scaled integer operands whose original ratio is \(r\). Thus every prime in \(F_r(t)\) supports an actual off-diagonal sum regardless of the common scaling. Since \(v/u<1\) and the cyclotomic polynomial is monic,

\[
 \log F_r(t)=t c_r+o(1),\qquad c_r=\varphi(2d_r)\log u>0.
\]

For distinct ratios \(r,s\) the following holds.

* When \(q_r=q_s\), the two cyclotomic indices differ. Their univariate polynomials have a nonzero integer resultant \(D_{rs}\) and an integral polynomial Bezout identity for this constant. If \(p\mid v\), neither homogeneous value is divisible by \(p\), by monicity and coprimality. If \(p\nmid v\), substitute \(u^t/v^t\) in that identity over \(\mathbf Z_p\). The homogeneous values differ from the resulting univariate values by units, hence their gcd divides \(|D_{rs}|\).
* When \(q_r\ne q_s\), the rationals \(r,s\) are multiplicatively independent. Apply the gcd estimate (1.3) of Corvaja and Zannier to \((r^{2t},s^{2t})\) in a fixed finitely generated subgroup of \(\mathbf G_m^2(\mathbf Q)\). For clarity, the negative of the sum of its finite-place terms is exactly the logarithm of the gcd of the reduced positive numerators of \(r^{2t}-1\) and \(s^{2t}-1\). The full all-place negative sum dominates this quantity. The heights on the right grow linearly in \(t\). Every pair is multiplicatively independent and the pairs are distinct. Consequently this gcd has logarithm \(o(t)\). The integer \(F_r(t)\) divides the first numerator since \(u^{td_r}+v^{td_r}\) divides \(u^{2td_r}-v^{2td_r}\), and similarly for \(s\). Hence \(\log\gcd(F_r(t),F_s(t))=o(t)\).

Put \(m=|R|\), \(c=\min_{r\in R}c_r\). One precise sufficient threshold \(t_0(B)\) is the least integer \(T\ge1\) such that, for all \(t\ge T\), all \(r\) satisfy \(\log F_r(t)>ct/2\) and all \(r\ne s\) satisfy \(\log\gcd(F_r(t),F_s(t))<ct/(2m)\). The finitely many estimates above prove this threshold exists. The argument supplies no effective numerical upper bound for it. For each \(r\) and \(t\ge t_0(B)\) one has

\[
 \log\gcd\big(F_r(t),\operatorname{lcm}_{s\ne r} F_s(t)\big)
 \le \sum_{s\ne r}\log\gcd(F_r(t),F_s(t)) < \log F_r(t).
\]

Use \(\operatorname{lcm}(\varnothing)=1\). For each \(r\) there is therefore a prime \(p_r\) whose valuation in \(F_r(t)\) strictly exceeds its valuation in every other \(F_s(t)\) (and is positive). These primes are distinct. A prime may still divide another factor to lower order. This proves the asserted count.

The placement of the quantifiers matters. The threshold depends on the entire base set. The bound does not apply at \(t=1\) to an arbitrarily changing sequence of base sets, nor does the gcd theorem quoted here give uniformity strong enough to settle the original minimum.

Primary source: P. Corvaja and U. Zannier, *A lower bound for the height of a rational function at S-unit points*, Monatsh. Math. **144** (2005), 203–224. The all-place statement is equation (1.3) following Corollary 1 and is also given in Proposition 2. [Author preprint](https://arxiv.org/pdf/math/0311030).

The source uses \(\log^-(x)=\min(0,\log x)\). At a rational prime \(p\), the negative of the local term is \(\min(\max(0,v_p(r^{2t}-1)),\max(0,v_p(s^{2t}-1)))\log p\). This is exactly the prime contribution to the gcd of the reduced numerators even when a denominator has positive valuation. Root independently checked the primary source, this local calculation, the fixed-set quantifiers, the cyclotomic resultant bound, and the strictly maximal valuation assignment. This is a handwritten supporting result.
