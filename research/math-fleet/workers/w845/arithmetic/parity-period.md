# Period of the ordinary nine-factor coefficient parity

The public MO-151173 discussion records the parity-period argument of @i-kacba on 30 November 2026, including the multiplicity 21 and the necessary divisibility by 10080 for a periodic signed solution. The following computes the reference parity directly. It uses the registered nine-factor product and requires no unmerged reduction.

Work in \(\mathbb F_2[[X]]\). The image of every sign is 1. The coefficientwise reduction of every signed product in the question therefore equals the reduction of its all-plus product
\[
 F(X)=\frac{X^9}{D(X)},\qquad D(X)=\prod_{k=1}^9(1-X^k).
\]
Consequently a flat signed coefficient is zero exactly when the corresponding ordinary coefficient is even, and is \(1\) or \(-1\) exactly when the ordinary coefficient is odd.

By Frobenius, grouping the factors by their odd parts gives \(D=\prod_r(1-X^r)^{m_r}\), with \((r,m_r)=(1,15),(3,3),(5,1),(7,1),(9,1)\). Let \(S=1-X^{315}\) and \(G_r=\sum_{j=0}^{315/r-1}X^{rj}\). Each \((1-X^r)G_r=S\). As \(\sum m_r=21\), the explicit polynomial \(Q=S^{11}\prod_rG_r^{m_r}\) satisfies
\[
 DQ=S^{32}=1-X^{10080}.
\]
Its degree is \(10035\), since \(\deg D=1+2+\cdots+9=45\). Thus \(X^9Q\) has degree \(10044<10080\). The expansion \(F=X^9Q\sum_{j\ge0}X^{10080j}\) repeats one block of 10080 coefficients starting at index zero.

To see minimality, suppose \(N>0\) is a period. Then \((1-X^N)F\) is a polynomial, and \(\gcd(D,X)=1\) implies \(D\mid1-X^N\). Each \(1-X^r\) with \(r\in\{5,7,9\}\) divides \(1-X^N\); reducing the exponent modulo \(r\) shows \(r\mid N\). Hence \(315\mid N\). Each odd-index factor \(1-X^r\) has a simple root at \(X=1\), so \(D\) has multiplicity 21 there. In characteristic two the multiplicity of \(1-X^N\) at 1 is \(2^{v_2(N)}\), which forces \(32\mid N\). Consequently \(10080\mid N\). The same divisibility is necessary for any periodic signed coefficient sequence, by reduction modulo two; this condition alone does not produce signs for the original existence claim.
