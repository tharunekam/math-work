# A Hausdorff gauge for possible positive derivatives

Let \(E=\{x\in(0,1): F'(x)\text{ exists and }0<F'(x)<\infty\}\). There are countably many sets \(E_n\) covering \(E\) such that their covering numbers by intervals of length \(h\) satisfy
\[
N(E_n,h)\ll_n \frac1h\,\frac{\log\log\log(1/h)}{\log(1/h)}\qquad(h\downarrow0).
\tag{1}
\]
The localized estimate below improves (1) by replacing its numerator by \(\log_4(1/h)\log_5(1/h)\), where \(\log_j\) is the \(j\)-fold iterated logarithm. Consequently \(E\) has **zero** Hausdorff measure for the gauge
\[
g(h)=h\,\frac{\log(1/h)}{\log\log\log(1/h)}
\]
at sufficiently small \(h\), and sigma-finite Hausdorff measure for the larger gauge \(h\log(1/h)/(\log_4(1/h)\log_5(1/h))\). In particular it is null for every \(h(\log(1/h))^\gamma\) with \(\gamma<1\). This controls the exceptional set more finely than Lebesgue nullity. It gives neither a Hausdorff dimension less than one nor a decision about any individual centre.

## One probability estimate for all centres

The squarefree separation and prefix jump results allow uniform classes of centres. Put \(r_m=\varphi(m)/m\). Every \(x\in E\) belongs to some \(E_n\) on which
\[
 |r_m-x|\ge\frac1{n m\log(2m)}\quad(m\text{ squarefree}),\qquad
 J_p^+(x)\ge 1/n\quad(p\ge n\text{ prime}).
\tag{2}
\]
Indeed the first follows from the [moving-cylinder obstruction](moving-cylinder-obstruction.md), positivity of finitely many distances and the infinite left derivative at an attained ratio. The second follows from the [prime cutoff criterion](prime-cutoff-differentiation.md) since \(J_p^+(x)\to xF'(x)>0\). Define \(E_n\) using (2) inside \(E\).

Fix a large prime \(Z\), take \(h=1/Z\), and let \(m=\prod_{p<Z}p^{B_p}\) be the random prefix. Equation (2) implies \(\Pr(|r_m-x|\le 2/Z)\ge1/(nZ)\) at every \(x\in E_n\). We prove the global bound
\[
 \Pr\big(\exists x\in E_n:\ |r_m-x|\le 2/Z\big)
 \ll_n \frac{\log\log\log Z}{\log Z}.
\tag{3}
\]
Throughout, all events involving the existence of a centre probe finitely many prefix patterns, so no projection measurability issue occurs.

Put \(K=\lceil 8\log\log Z\rceil\). The probability of \(\omega(m)>K\) is \(O((\log Z)^{-2})\), since \(\mathbb E 2^{\omega(m)}=\prod_{p<Z}(1+1/p)\ll\log Z\). On the remaining event, list the selected primes in increasing order and denote their successive squarefree products by \(Q_j\), with \(Q_0=1\). Assume \(|r_m-x|\le2/Z\) for a centre satisfying (2). Then \(m\ge W=\sqrt Z\) for large \(Z\). While \(Q_j<W\), one has
\[
 |r_{Q_j}-x|\ge1/[nQ_j\log(2Q_j)]>4/Z.
\]
Monotonicity gives \(r_{Q_j}\ge r_m\ge x-2/Z\), hence \(r_{Q_j}>x+4/Z\). Thus
\[
 \frac1{2nQ_j\log(2Q_j)}
 \le r_{Q_j}-r_m\le\sum_{i>j}\frac1{p_i}\le\frac{K}{p_{j+1}}.
\tag{4}
\]
For any intermediate threshold \(V\le W\), all primes through and including the first crossing \(Q_s\ge V\) satisfy \(p_{j+1}\le t(V)Q_j\) for \(j<s\), where \(t(V)=2nK\log(2V)\). In particular \(Q_s\le t(V)V^2\).

## The maximal dense component

A positive integer with increasing distinct primes \(p_j\) and exponents \(e_j\) has \(t\)-dense divisors if and only if \(p_j\le t\prod_{i<j}p_i^{e_i}\) at each step. Extend each independent Bernoulli bit to a geometric valuation \(V_p\) of distribution \(\Pr(V_p=k)=(1-1/p)p^{-k}\) such that \(B_p=\mathbf1_{V_p>0}\). Increasing exponents can only facilitate the dense-divisor inequalities. If the squarefree process has a \(t\)-dense initial prefix of size at least \(V\), the geometric process has such a prefix of size at least \(V\).

In the geometric process the probability that the maximal initial \(t\)-dense product equals a prescribed \(a\) with \(t\)-dense divisors is exactly \(M(ta)/a\), where \(M(u)=\prod_{p\le u}(1-1/p)\). The event prescribes \(V_p=v_p(a)\) for all \(p\le ta\); the first subsequent active prime exceeds \(ta\). Weingartner's Lemma 6 says these disjoint probabilities sum to one for every real \(t\ge2\). The uniform estimate of Saias gives \(D(u,t)\ll u\log t/\log u\) for \(u\ge t\), where \(D\) counts integers with \(t\)-dense divisors. Mertens and partial summation therefore give, with an absolute constant,
\[
 \Pr(\text{some initial }t\text{-dense product reaches }V)
 \le \sum_{a\ge V,\ a\ t\text{-dense}}\frac{M(ta)}a
 \ll \frac{\log t}{\log V}\qquad(V\ge t\ge2).
\tag{5}
\]
Indeed the sum is bounded by a constant times \(\int_{V/2}^\infty D(u,t)\,du/[u^2\log u]\) for \(V\ge2t\); the remaining \(t\le V\le2t\) case follows from total probability one. The component law and the uniform count appear as Lemma 6 and equation (2) respectively in [Weingartner, *Practical numbers and the distribution of divisors*](https://arxiv.org/pdf/1405.2585). The underlying counting result is [Saias, *Entiers à diviseurs denses 1*](https://www.sciencedirect.com/science/article/pii/S0022314X97920576).

## Two stopping thresholds

Take \(W_0=\log Z\) and \(t_i=t(W_i)\), where \(W_1=W\). Run the independent ordered prime process until its first squarefree product \(q_0\ge W_0\); use the actual success event only when that prefix is \(t_0\)-dense and \(q_0\le t_0W_0^2\le W_0^3\). This event is measurable at the stopping prime, and its probability is at most
\[
 O\!\left(\frac{\log t_0}{\log W_0}\right)
 = O_n\!\left(\frac{\log\log\log Z}{\log\log Z}\right)
\]
by (5). A near-centre pattern with \(\omega(m)\le K\) must pass this test by (4).

For any successful stopping prefix, the later prime bits are independent and fresh. On a near-centre path, they must extend the squarefree product from \(q_0\) to at least \(W\), with each next prime at most \(t_1q_0\) times their own preceding squarefree product. Majorize their probability by a new full geometric process with parameter \(t'=t_1q_0\). Add independent smaller prime coordinates up through the stopping prime, which is at most \(q_0\le t'\). All these extra primes automatically pass the initial dense-divisor test. They and the increased exponents enlarge the available preceding product. Thus the new process must reach at least \(W/q_0\). By (5), uniformly in the stopping prefix, this second success probability is at most
\[
 O\!\left(\frac{\log(t_1q_0)}{\log(W/q_0)}\right)
 =O_n\!\left(\frac{\log\log Z}{\log Z}\right).
\]
Here \(q_0\le(\log Z)^3\) and \(W=\sqrt Z\) ensure \(W/q_0\ge t_1q_0\) eventually. Multiplying the two bounds, then adding the exceptional probability of \(\omega(m)>K\), proves (3).

## Localization at early primes

Write \(L_j=\log_j Z\), take \(y=L_2^{3/2}\), and put \(V=L_2^{1/4}\), so \(y=V^6\). Let \(D_n\) denote the closed set of centres satisfying the first condition of (2), with no derivative or jump requirement. The estimate (3), prior to covering, also holds with \(D_n\) in place of \(E_n\). Its proof only used separation. It remains valid at target radius \(2/Z\) if the cutoff on prime bits is any fixed power \(Z^A\) for fixed \(A>0\), with no primality requirement on the scale: the only upper-cutoff input was \(\mathbb E 2^{\omega(m)}\ll_A\log Z\). In particular
\[
 u:=\Pr(\operatorname{dist}(R_y,D_n)\le 2/V)
 \ll_n \frac{\log_3 V}{\log V}\ll_n L_5/L_3 .
\tag{6}
\]

Let \(H_Z\) be the two successful prefix tests just used (first crossing through \(W_0\) satisfying the stated bounds and then a \(t_1\)-dense extension through \(W\)). Given the bits through \(y\) with squarefree product \(a\), we claim
\[
 \Pr(H_Z\mid (B_p)_{p\le y})\ll_n (L_3+\log a)/L_1 .
\tag{7}
\]
If \(a\le\sqrt{W_0}\), the first crossing remains in the future. Its conditional probability is \(O(\log(t_0a)/\log(W_0/a))\) by exactly the geometric majorization used above, since \(y\le t_0a\) eventually. The previous uniform second-stage bound \(O_n(L_2/L_1)\) still applies after that stopping prime. The product proves (7). If \(a>\sqrt{W_0}\), discard the first test entirely. Every step on a successful path obeys the \(t_1\)-dense condition through the crossing of \(W\), since \(t_0\le t_1\). Starting with the known \(a\), the future probability is at most \(O(\log(t_1a)/\log(W/a))\). Indeed \(y\le t_1a\) and, by the elementary Chebyshev bound, \(\log a\le\sum_{p\le y}\log p=O(y)=o(L_1)\); thus \(a<W\) for all early patterns. Here \(L_2\ll\log a\), which gives (7) also in this case.

For the independent tail \(U_y=\sum_{p>y}B_p/p\), one has \(\mathbb E e^{yU_y}\ll1\), since \(e^{y/p}-1\ll y/p\) and \(y\sum_{p>y}p^{-2}\ll1\). Thus \(\Pr(U_y>1/V)\ll e^{-y/V}=o(1/L_1^2)\). If the final tested finite prefix is within \(2/Z\) of \(D_n\), its earlier prefix \(R_y\) belongs to the event in (6) except on this negligible tail. Also \(\mathbb E\exp(\log a/\log y)\ll1\): expanding the Euler product, use \(p^{1/\log y}-1\ll\log p/\log y\) for \(p\le y\) and \(\sum_{p\le y}\log p/p\ll\log y\). Conditional Jensen on any event of probability \(u>0\) consequently bounds the truncated first moment of \(\log a\) there by \(O((\log y)u\log(e/u))\). Combining (6), (7) and the discarded \(\omega(m)>K\) error yields
\[
 \Pr(\operatorname{dist}(R_{Z-},D_n)\le 2/Z)
 \ll_n L_3 u\log(e/u)/L_1+O_n(L_1^{-2})
 \ll_n L_4 L_5/L_1 .
\tag{8}
\]
Thus the localization gives the asserted explicit improvement, even for the closed separation set before imposing the positive jump condition.

## Covering and comparison with previous dimensions

Take a maximal \(5/Z\)-separated set of centres in \(E_n\). The radius-\(2/Z\) intervals about these centres are disjoint. Each contains prefix mass at least \(1/(nZ)\), and together they only use the event in (3). Their number is \(O_n(Z\log\log\log Z/\log Z)\). The enlarged radius-\(5/Z\) intervals cover \(E_n\). Choosing primes \(Z\asymp1/h\) with \(10/Z\le h\) gives (1). Using (8) in this identical packing argument improves the numerator to \(L_4L_5=o(L_3)\). The Hausdorff-gauge conclusions follow by summing the costs of the fixed-scale covers and taking the countable union.

The 1939 singularity theorem gives Lebesgue nullity of \(E\). A full-measure carrier of Hausdorff dimension zero would concern almost every sample of the Euler law, whereas \(E\) is null both for that law and for Lebesgue measure. The recent preprint by Sehrawat explicitly distinguishes the integer-law differentiability question from its results about full-measure carriers, typical prefix approximations and the shifted-prime law in Remark 6.20. Neither that remark nor the dense-divisor counting theorem states (1). This comparison does not establish priority. [Erdős](https://www.renyi.hu/~p_erdos/1939-11.pdf) · [Sehrawat, arXiv:2603.11196v18, Remark 6.20](https://arxiv.org/pdf/2603.11196).
