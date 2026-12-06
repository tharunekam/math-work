# Active primes within \(O(1/\log\log x)\) of one half on many scales

Fix \(c_0>0\) and \(0<\eta<1\). Let \(S\) be any set of primes at most \(x\) and assign one residue class to each prime in \(S\). Suppose these classes cover an interval of at least \(c_0x\) integers. For sufficiently large \(x\), at least \(\gg_{\eta,c_0}(\log x)^{1-\eta}\) complete dyadic prime bands have
\[
 \frac{\sum_{p\in I\cap S}1/p}{\sum_{p\in I}1/p}
 >\frac12-\frac{C_{\eta,c_0}}{\log\log x}. \tag{1}
\]
There is a counting version of (1) on bands of ratio \(1+1/\log\log x\), with the same order of lower bound on their number and a possibly larger constant in the deficit. The result applies to every actual subcover, including an inclusion-minimal one. The Ford–Green–Konyagin–Maynard–Tao lower bound gives such intervals for each fixed \(c_0\) and all sufficiently large \(x\). Richards's elementary \(3\bmod4\) construction gives a linear-length cover by a set of primes of density one half. [Ford et al.](https://arxiv.org/abs/1412.5029) · [Richards](https://doi.org/10.1016/0001-8708(82)90051-2)

## Uniform estimates

Take \(y=\lfloor c_0x\rfloor\), \(L=\log y\), \(U=\log L\), and fix \(0<\sigma<\min(\eta/4,1/6)\). Put
\[
 \epsilon=L^{-\sigma},\qquad \kappa=\tfrac12-K/U,\qquad
 w=\exp(L^{1-3\sigma}),\qquad z=y^{1-\epsilon}.
\]
Choose the fixed \(K>0\) below. Eventually \(1/4<\kappa<1/2\). Keep every active prime up to \(w\). In each complete or truncated upper band, keep the active primes successively subject to a budget of \(\kappa\) times the band's total prime harmonic mass. If the budget would be exceeded, stopping before the first overshoot loses at most the reciprocal of the lower endpoint in unused budget. In particular every band with omitted active primes exceeds the indicated budget.

Let \(V\) be the product of the factors \(1-1/p\) at kept primes up to \(y\). Write \(V(v)\) for the same product up to \(v\). When \(u\geq w\), \(V(u)/V(v)\ll(\log v/\log u)^\kappa\) for \(v\geq u\). More precisely the multiplicative error is \(1+O(1/\log u)\). Complete geometric bands satisfy the harmonic budget. Each of the two boundary fragments lies in a dyadic interval of prime harmonic mass \(O(1/\log u)\). Mertens's theorem and \(\sum_{p\geq u}p^{-2}=O(1/u)\) give the product bound with an absolute local constant for both band choices. Below \(w\), the dimension-one product bound applies. In particular
\[
 V\gg (\log w)^{-(1-\kappa)}L^{-\kappa}
 =L^{-1+3\sigma(1-\kappa)}.
\]

Sieve the disjoint kept stocks \(p\leq w\) and \(w<p\leq z\) at respective levels \(D_0=w^{U^2}\) and \(D_1=y/(L^3D_0)\). The first stock has upper and lower main coefficient \(1+O((U^2)^{-U^2/2})\) relative to its product. For the second, \((\log D_1)/(\log z)-1\sim\epsilon\), since \(U^2L^{-3\sigma}+3U/L=o(\epsilon)\). Its product bound satisfies the ambient half-dimensional hypothesis with an absolute constant. Friedlander–Iwaniec's (B.1)–(B.2) give an upper coefficient at most \(2+O(L^{-1/6})\) and a lower one at least \(\tfrac12\sqrt{(1+o(1))\epsilon}-O(L^{-1/6})\). Use the vector lower weight \(I_0^-I_1^+ + I_0^+I_1^- - I_0^+I_1^+\). The CRT remainder is at most \(3D_0D_1=3y/L^3\), since each product divisor has a unique factorization between the two stocks and each component weight has absolute value at most one. As \(L^{-1/6}=o(\sqrt\epsilon)\), at least \(c\sqrt\epsilon\,yV\) sites survive these kept rows, for an absolute \(c>0\). These bounds use the quantitative fundamental lemma and the classical semilinear sieve. [Kurlberg–Lester–Rosenzweig, Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3CCB969E058792C1803466AE0EF29136/S2050509423000336a.pdf) · [Friedlander–Iwaniec, Appendix B](https://doi.org/10.1007/s11511-009-0033-z)

Debit *every* active row of prime \(q>z\) against those surviving sites. For \(z<q\leq y\) group the progression lengths \(y/q\) in the bands \(H\leq y/q<2H\), \(H=2^j\). Each band contains \(O(y/(HL))\) primes \(q\) by Chebyshev. The indices of each row run through an interval of length at most \(2H+1\). Every kept prime \(p\leq H^{1/4}\) excludes one class in that interval. It is a distinct prime from \(q\), since \(H\leq y^\epsilon\). The usual dimension-one upper sieve at level \(H^{1/2}\) bounds the remaining count by \(CHV(H^{1/4})+O(\sqrt H)\), with a uniform constant. The error is absorbed in that main bound by ordinary Mertens, including bounded \(H\) by enlarging \(C\).

For \(H\geq w^4\), the sum of the costs normalized by \(yV\) is at most
\[
 C L^{\kappa-1}\sum_{j\leq \epsilon L/\log 2}(1+j)^{-\kappa}
 \leq C'\epsilon^{1-\kappa}
 = C'e^{-\sigma K}\sqrt\epsilon .
\]
Here \(C'\) is uniform for \(1/4\leq\kappa\leq1/2\). Choose \(K\) so this is below \(c\sqrt\epsilon/4\). For smaller \(H\), the product-ratio majorant is
\(C(L/\log w)^\kappa\log w/\log(2H)\). The entire short contribution is thus
\[
 O\big((\log w/L)^{1-\kappa}(1+\log\log(3w))\big)
 =O(L^{-3\sigma(1-\kappa)}U)=o(\sqrt\epsilon).
\]
If \(x>y\), the additional primes \(y<q\leq x\) hit at most \(\pi(x)=O_{c_0}(y/L)=o(\sqrt\epsilon\,yV)\) sites. All these estimates concern arbitrary choices of the large-prime residues.

At least \(c\sqrt\epsilon\,yV/2\) sites must therefore be hit by omitted active primes \(w<q\leq z\). For one such \(q\), \(H=y/q\geq y^\epsilon\). Sieve its progression indices to \(H^{1/4}>w\). Every kept prime in this sieve differs from the omitted \(q\) and is below the preliminary bound \(z\). The same upper sieve and the product estimate bound a single row by \(C(y/q)V\epsilon^{-\kappa}\). Consequently the omitted primes in this range have reciprocal mass \(\gg\epsilon^{\kappa+1/2}\gg L^{-\sigma}\).

Each upper band has reciprocal mass \(O(1/\log w)\), as it lies in a dyadic-sized interval. At least \(\gg L^{1-4\sigma}\) bands exceeded their budgets, and deleting the two boundary fragments costs at most two. Since \(4\sigma<\eta\), this proves (1). On a band of ratio \(1+1/U\), harmonic density \(>\kappa\) implies counting density \(>\kappa/(1+1/U)\). The same dyadic upper bound suffices without any short-interval prime number theorem.

The finite row-counting consequence after clearing denominators is formalized in [SupportMass.lean](subcritical-native/SupportMass.lean). The sieve estimates and the uniform rates in this note are paper deductions. They constrain the support of a linear-length cover and leave the unrestricted asymptotic order of \(Y(x)\) open.
