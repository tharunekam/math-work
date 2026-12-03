# The size of a bounded-conductor cyclotomic multinomial clique

Fix \(C\ge2\) and an integer \(D\ge2\). For \(\lambda\vdash d\le D\) let
\[
 M_\lambda(q)=[d]_q!\big/\prod_{a\in\lambda}[a]_q!,\qquad
 [d]_q!=\prod_{j=1}^d (q^j-1)/(q-1).
\]
Thus \(M_\lambda\) is a Gaussian multinomial, a monic polynomial with nonnegative integer coefficients, constant coefficient 1, degree \(h_\lambda\le K=\binom D2\) and cyclotomic factorization. These facts follow from the product of Gaussian binomials and the Gaussian Pascal recurrence. Let \(F_\lambda(T)=T^{K-h_\lambda}M_\lambda(T^2)\).

**Theorem.** Let \(n\) such labels have distinct positive values \(a_i=F_i(1)\). Suppose every restricted sum \(F_i+F_j\) is a nonzero scalar times a monomial times a product of cyclotomic polynomials. Suppose also that the union of primes dividing the \(a_i+a_j\) has cardinality \(k\le\pi(CD)\). Then
\[
 n\ll_C D^{4/3}\log(2D).
\]
There is no bound on the cyclotomic indices or their multiplicities in the hypotheses. If every index is at most \(CD\) and every scalar has support among the primes up to \(CD\), the required arithmetic bound holds automatically by evaluation at 1. The implicit constant depends only on \(C\). The proof uses the following established arithmetic inequality for positive integer cliques, proved in [NONLINEAR.md](../construction/NONLINEAR.md): for all \(n\ge2\), with an absolute constant and \(H_* = \max_{i<j}(a_i+a_j)/\gcd(a_i,a_j)\),
\[
 n\ll k\bigl(\log H_*+\log(2n)\bigr).
\]
This follows since the maximum primitive prime-power factor is at most \(H_*\), and the weighted missing-prime sum in that note is asymptotic to \(n^2\). Enlarge the constant to cover finitely many smaller \(n\).

## The arithmetic information in a Taylor coefficient

For \(r\ge1\) put \(L_r=\prod_{p\le r+1}p^{\lfloor r/(p-1)\rfloor}\) and \(B_{i,r}=L_r[u^r]F_i(1+u)/a_i\). For every scalar-times-monomial-times-cyclotomic polynomial \(G\) with \(G(1)\ne0\), the analogous scaled normalized coefficient is integral. Only \(\Phi_{p^a}(1)=p\) can introduce a denominator \(p\); all other cyclotomic values at 1 are units except the excluded vanishing \(\Phi_1\). Since \(\Phi_{p^a}(1+u)\equiv u^{\varphi(p^a)}\pmod p\), taking any normalized factor coefficient with denominator \(p\) consumes at least \(p-1\) Taylor degrees. Summing degrees in each term of the product bounds the total denominator by \(L_r\). Monomials introduce none, and scalars cancel. The individual \(F_i\) also satisfy the hypothesis, because replacing \(q\) by \(T^2\) preserves cyclotomic support.

By linearity and normalization of a pair sum, \((a_i B_{i,r}+a_j B_{j,r})/(a_i+a_j)\) is integral. Hence \((a_i+a_j)/\gcd(a_i,a_j)\) divides \(B_{i,r}-B_{j,r}\). For any order where the labels vary, let \(M\ge1\) be their range. If two labels differ the primitive sum is bounded by \(M\). For a pair with equal labels, choose a common anchor \(b\) with a different label and write \(a_i/b=s_i/t_i\), \(a_j/b=s_j/t_j\) in lowest terms. Then \(s_i+t_i,s_j+t_j\le M\), so the reduced numerator plus denominator of \(a_i/a_j\) is at most \(s_it_j+s_jt_i\le2M^2\). Thus \(H_*\le2M^2\). Root supplied this common-anchor argument.

## Boundary moments

For two labels write
\[
 \eta(a)={\bf1}_{a=d_\lambda}-\#\{u\in\lambda:u=a\}
         -{\bf1}_{a=d_\mu}+\#\{u\in\mu:u=a\},\qquad a\ge1.
\]
Zero-size partitions, if included, contribute no positive boundary at their order. We have \(\sum_a a|\eta(a)|\le4D\) and \(\sum a\eta(a)=0\). Distinct ordinary values imply \(\eta\ne0\), because their quotient is \(\prod_a (a!)^{\eta(a)}\). Let \(L\le D\) be the largest active index. Put \(x_a=2a+1\), \(y_a=x_a^2\), \(w_a=\eta(a)x_a(x_a^2-1)\). The nonzero \(w_a\) are integers and \(\sum|w_a|\ll D^3\).

Suppose normalized Taylor coefficients of the two labels at \(T=1\) agree up to order \(2s\). Then the logarithms after \(T=e^t\) agree to the same order. For \(j=1,\ldots,s\), the coefficient of \(t^{2j}\) in their difference is a nonzero constant times \(\sum_a\eta(a)S_{2j}(a)\), where \(S_{2j}(a)=\sum_{b=1}^a b^{2j}\). To see this, factor each q-multinomial into \([b]_{e^{2t}}\). Its logarithm contains \(\log(\sinh(bt)/(bt))-\log(\sinh t/t)\); the latter term cancels because \(\sum a\eta(a)=0\). Euler's sine product gives the nonzero Taylor coefficients \((-1)^{j+1}\zeta(2j)/(j\pi^{2j})\) for \(\log(\sinh t/t)\). Centering adds only a linear term.

Faulhaber's polynomial for \(S_{2j}\) is odd in \(x=2a+1\) and vanishes at \(x=\pm1\). Indeed its reflection at \(a\mapsto-a-1\) has the opposite sign by the recurrence \(S(a)-S(a-1)=a^{2j}\) and \(S(0)=S(-1)=0\). Thus it equals \(x(x^2-1)R_{j-1}(x^2)\) with \(\deg R_{j-1}=j-1\) and nonzero leading coefficient. The triangular family \(R_0,\ldots,R_{s-1}\) spans every polynomial of degree below \(s\). Accordingly
\[
 \sum_a w_a P(y_a)=0 \quad (\deg P<s).
\]

For a short first bound, each partition has at most \(\sqrt{2D}\) different positive parts, so there are at most \(2\sqrt{2D}+2\) active nodes. An interpolating polynomial of degree below this number can isolate any one active node, contradicting the moment vanishing. Thus some normalized Taylor coefficient differs at order \(O(\sqrt D)\). This boundary argument and its first application were supplied independently by the construction researcher.

## A smaller separating polynomial

There is an absolute constant \(c\) and a real polynomial of degree at most \(cD^{1/3}\log(2D)\) for which \(\sum_a w_aP(y_a)\ne0\). It suffices to arrange \(P(y_L)=1\) and \(\sup_{a<L,\,w_a\ne0}|P(y_a)|<1/(2\sum_a|w_a|)\), since \(|w_L|\ge1\). Handle \(L=1\) by the constant polynomial. Two constructions apply for \(L\ge2\).

* Map \([0,y_{L-1}]\) linearly onto \([-1,1]\), and apply a Chebyshev polynomial of degree \(m\). At \(y_L\) the transformed argument is \(1+2(y_L-y_{L-1})/y_{L-1}\ge1+c_0/L\) for an absolute \(c_0>0\). Since \(T_m(\cosh u)=\cosh(mu)\), the value grows at least as \(\tfrac12\exp(c_1m/\sqrt L)\), while it is bounded by 1 on the lower interval. Normalizing its value to 1 at \(y_L\) gives the desired smallness at degree \(O(\sqrt L\log(2D))\).
* Annihilate the active nodes with \(L/2<a<L\) using \(W(y)=\prod (y-y_a)/(y_L-y_a)\). There are at most \(8D/L\) such nodes because \(\sum a|\eta(a)|\le4D\). On \(0\le y\le (L+1)^2\), \(|W(y)|\le(y_L)^{8D/L}\), using integrality and distinctness of the nodes. Every remaining smaller node has \(y_a/y_L\le (L+1)^2/(2L+1)^2\le9/25\). Multiplying \(W\) by \((y/y_L)^m\), with \(m\) a sufficiently large absolute multiple of \((1+D/L)\log(2D)\), gives the required smallness and keeps the same order of degree.

Take the first construction when \(L\le D^{2/3}\) and the second otherwise. Combining with the preceding moment identity shows that some normalized Taylor coefficient differs at order \(O(D^{1/3}\log(2D))\).

## Conversion to a clique bound

Write \(r\) for the first Taylor order varying anywhere in the clique. By the preceding argument on any pair of distinct values, \(r\ll D^{1/3}\log(2D)\). The exact integrality bound above gives labels \(0\le B_{i,r}\le L_r\binom{2K}{r}\), with \(\log L_r\ll r\log(2r)\); indeed \(r/(p-1)\le4\lfloor(r+1)/p\rfloor\) and \(\sum_p\lfloor(r+1)/p\rfloor\log p\le\log((r+1)!)\). By the common-anchor argument all primitive sums are at most twice the square of the label range, so \(\log H_*\ll r\log(2D)\). The established primitive-height comparison gives
\[
 n\ll k(\log H_*+\log(2n))
   \ll_C D r + D\log(2n)/\log(2D).
\]
The last logarithmic term does not require the scalar-one degree bound. There are at most \(2^{D+1}\) candidate partitions, by bounding partitions by compositions, so a first application gives \(n=O_C(D^2)\). Substitution gives \(n\ll_C D(r+1)\). The short Vandermonde bound yields \(n\ll_C D^{3/2}\). The two separating polynomials improve this to
\[
                    n\ll_C D^{4/3}\log(2D).
\]
The proof does not exclude unbounded \(n/D\). Without the hypothesis controlling the numerical prime support, the height-comparison step is unavailable.

**Review.** On 2026-12-03 the construction researcher independently checked both separating polynomials and the resulting exponent. Root independently checked the integer-mass isolation, the two degree bounds and the common-anchor arithmetic step. This is a handwritten supporting theorem for the specified dictionary.
