# An elementary binary family with a 2q-site empty arc

For \(q=2^k\), \(k\) odd and \(q\ge2^{224}\), a quadratic Bose ruler of \(q\) marks has \(2q\) consecutive empty sites, so \(h((q-1)^2-2)\ge q\). This version needs only finite cyclic character orthogonality and the explicit [exceptional-cubic calculation](bose-exceptional-curve.md).

Let \(F=\mathbb F_q,\ E=\mathbb F_{q^2}\), and take \(\omega\in\mathbb F_4\) of order three. Since \(k\) is odd, \(\omega^q=\omega^2\). The locus \(L=\{x\in E:x^q+1=\omega(x+1)\}\) is a line of size \(q\). Indeed the map \(u\mapsto u^{q-1}\) onto the norm-one group takes value \(\omega\), and if \(\beta\) is one preimage then \(L=1+\beta F\). It contains 1 and omits 0. The trace \(t=x+x^q=(1+\omega)(x+1)\) parametrizes \(L\) bijectively over \(F\). The norm of \(x+1\) is \(\omega (x+1)^2=t^2\), so \(n=xx^q=t^2+t+1\).

For a nontrivial multiplicative character \(\chi\) of \(E^\times\),
\[
 \left|\sum_{x\in L}\chi(x)\right|^2
 =q+\sum_{u\in E^\times\setminus F^\times}\chi(u)
 =q-\sum_{u\in F^\times}\chi(u)\ \le q .
\]
For \(u\notin F^\times\), \(L,uL\) are nonparallel affine lines meeting once. Their intersection yields the unique ordered pair in \(L\) with ratio \(u\). For \(u\in F^\times\setminus\{1\}\) they are disjoint parallel lines, as \(L\) omits zero. The diagonal contributes \(q\).

Let \(M=q^2-1,\ \theta=\varphi(M)/M,\ W=2^{\omega(M)}\). Multiplicative-character inclusion–exclusion in the cyclic group gives at least \(\theta(q-(W-1)\sqrt q)\) primitive points on \(L\). We have \(\theta\ge1/W\) and \(W\le2^{54}M^{1/8}\le2^{54}q^{1/4}\), separating the 54 primes below 256 from larger primes, for which \(2\le p^{1/8}\). Thus \(W\le\sqrt q/4\) in the claimed range and more than two primitive points remain. At such a point the previous exceptional expression \(t^3+nt+n+n^2\) equals \(t^2(t+1)^2\), excluding at most two points. Choose a primitive \(x\) away from both.

The nonzero cubic mean produces a phase avoiding trace one for \(2q-1\) sites. If no run can be extended to \(2q\), its neighbors on both ends have trace one. As shown in [the endpoint calculation](bose-two-extra-sites.md), its phase would then equal \(z=x(1-x^2)/(y^2-x^2)\), where \(y=x^q\). But
\[
 \operatorname{Tr}(z)=\frac{t^2+n+1}{t}=1
\]
on \(L\), contradicting avoidance at site zero. The complementary interval contains all marks and has \(q^2-1-2q\) sites.
