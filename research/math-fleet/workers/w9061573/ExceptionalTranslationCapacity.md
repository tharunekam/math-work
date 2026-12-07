# A measure on the extremal translations of a singleton sieve

Let \(D\) be a set of distinct positive moduli with prescribed residues \(a_q\bmod q\). In \(G=\widehat{\mathbb Z}\), let \(\beta\) be the Haar measure of \(\bigcup_{q\in D}[a_q]_q\). Define

\[
F_N(z)=H_N^{-1}\sum_{n\le N}\frac1n\mathbf1_{\{\exists q\in D:\ q\le n,\ n\equiv a_q+z\pmod q\}},\qquad
\Lambda=\limsup_{N\to\infty}\max_{z\in G} F_N(z),
\quad H_N=\sum_{n\le N}1/n.
\]

Write \(L_m=\operatorname{lcm}(1,\ldots,m)\). A level \(m\) cylinder is a residue modulo \(L_m\).

**Theorem.** Suppose \(\Lambda>\beta\). The set

\[
E=\{z:\liminf_N F_N(z)=\beta,\quad \limsup_N F_N(z)=\Lambda\}
\]

contains a compact set supporting a Borel probability \(\nu\) with

\[
\sup_r\nu([r]_{L_m})\le \exp(-m/\log m)
\qquad\text{for all sufficiently large integers }m.
\tag{1}
\]

In particular \(E\) has infinite Hausdorff dimension for the cutoff metric defined below. If a fixed weaker upper excursion \(\limsup F_N\ge\alpha\), \(\beta<\alpha<\Lambda\), suffices, the exponent in (1) can be replaced by \(-c_\alpha m\log\log m/\log m\) for some \(c_\alpha>0\), while retaining \(\liminf F_N=\beta\).

## A peak with free prime coordinates

Fix \(0<\varepsilon<1/10\) and a large peak scale \(N\), and write \(H=\log N\), \(y=\lfloor\varepsilon H/10\rfloor\). All limits in this section are taken with \(\varepsilon\) fixed. Let \(z_*\) achieve \(\max F_N\). Assign to each hit \(n\le N\) one witnessing modulus \(q(n)\), for example the least. Its assigned weight is \(1/(nH_N)\). The total weight assigned to any \(q\) is at most \(1/q\), since the active class consists of \(a+kq\) with \(k\ge1\), where \(0\le a<q\) is its normalized residue. This uses one residue per modulus. The sum of the assigned weights is at most one.

Choose a constant \(\gamma=\gamma(\varepsilon)>0\) as specified next. For \(y<p\le N\) release the prime independently with probability

\[
\rho_p=\gamma\frac{\log\log p}{\log p}.
\]

For large \(N\) these probabilities lie between zero and one. Write \(f(q)=\sum_{y<p\mid q}\rho_p\) for \(q\le N\). We first show

\[
\sum_{\substack{q\le N\\ f(q)>\varepsilon^2}}\frac1q=o(1).
\tag{2}
\]

Take \(A=3/\varepsilon^2\), \(\lambda=A\log H\), and choose \(A\gamma<1/8\). For large \(N\), the decrease of \((\log\log x)/\log x\) on \([y,\infty)\) and \(\log y=\log H+O_\varepsilon(1)\) imply

\[
\sup_{p>y}e^{\lambda\rho_p}\le (\log y)^{1/3}.
\]

The Euler factors for \(e^{\lambda f(q)}\), together with \(\prod_{p\le N}(1-1/p)^{-1}\ll\log N\), give

\[
\sum_{q\le N}\frac{e^{\lambda f(q)}}q
\ll H\exp\!\left(\sum_{y<p\le N}\frac{e^{\lambda\rho_p}-1}{p}\right).
\]

Indeed the local Euler factor over all powers of \(p>y\) is \((1-1/p)^{-1}(1+(e^{\lambda\rho_p}-1)/p)\). Partial summation using \(\pi(x)\ll x/\log x\) gives \(\sum_{p>y}\rho_p/p\ll\gamma\log\log y/\log y\). The exponential's logarithm is consequently at most

\[
\lambda(\log y)^{1/3}\sum_{p>y}\rho_p/p
=O_\varepsilon((\log y)^{1/3}\log\log y)=o(\log H).
\]

Multiplying by \(e^{-\lambda\varepsilon^2}=H^{-3}\) proves (2). The expected lost weight when removing every assigned witness containing a released prime is now at most \(\varepsilon^2+o(1)\). For \(f(q)\le\varepsilon^2\) the union bound gives a loss probability at most \(\varepsilon^2\), and (2) handles all other witnesses. In particular the probability that the lost weight exceeds \(\varepsilon\) is at most \(\varepsilon+o(1)\).

There is simultaneously enough freedom at all intermediate levels. With probability \(1-o(1)\), the released set \(P\) satisfies

\[
\sum_{\substack{p\in P\\p\le m}}\log p
\ge c_0\gamma\,\Phi(m),\qquad
\Phi(m)=m\frac{\log\log m}{\log m},\qquad 4y\le m\le N,
\tag{3}
\]

for an absolute \(c_0>0\). To see this, take the complete dyadic intervals \((u,2u]\subseteq(y,N]\) with \(u=2^j y\), including \((y,2y]\). By the prime number theorem, the expected count of released primes there is at least \(c\gamma u\log\log u/(\log u)^2\). The lower-tail Chernoff inequality for independent Bernoulli trials bounds the probability of fewer than half this count by the exponential of minus one eighth of that mean. The sum of these error bounds is \(o(1)\) as \(y\to\infty\). For example the means exceed \(c\gamma\sqrt{2^jy}\) uniformly for large \(y\). For every \(m\ge4y\), the last complete interval ending at or below \(m\) starts at \(u\ge m/4\). Each of its primes contributes at least \(\log u\), giving (3).

Choose one \(P\) satisfying (3) and losing at most \(\varepsilon\) of the assigned weight. Let \(D'\) retain only moduli having no prime factor in \(P\). Then \(F_N^{D'}(z_*)\ge F_N(z_*)-\varepsilon\). For \(0\le b<L_y\), translating hits forward gives

\[
F_N^{D'}(z_*+b)\ge F_N^{D'}(z_*)-H_{\min(b,N)}/H_N
\ge F_N(z_*)-2\varepsilon
\tag{4}
\]

for sufficiently large \(N\). Here \(\log L_y=(1+o(1))y\) by the prime number theorem, so the last loss is smaller than \(\varepsilon\). Changing coordinates at primes in \(P\) leaves the truncated \(D'\)-sieve unchanged. All translations agreeing with \(z_*+b\) at the other prime powers through level \(N\) therefore satisfy (4) for the original sieve.

## Branching, recovery and the intermediate cylinder estimates

Set \(g(m)=m/\log m\) for large \(m\). We construct nested finite unions of cylinders with compatible probability masses. At each stage endpoint \(K\) we maintain the stronger bound

\[
\max_r\nu([r]_{L_K})\le e^{-10g(K)}.
\tag{5}
\]

Start at a sufficiently large level with its uniform Haar distribution. This satisfies (5) since \(\log L_K\sim K\).

At peak stage \(j\) take \(\varepsilon=\varepsilon_j\downarrow0\) and the corresponding \(\gamma_j\) from (2). There are arbitrarily large \(N\) such that \(\max F_N\ge\Lambda-\varepsilon_j\). Choose one large enough that \(y>4K\), the preceding estimates hold, and

\[
c_0\gamma_j\log\log(4y)\ge 10.
\tag{6}
\]

In a parent \([r]_{L_K}\), choose \(b\) uniformly among the integers \(0\le b<L_y\) with \(z_*+b\equiv r\pmod{L_K}\). Exactly \(L_y/L_K\) choices exist. Through level \(N\) keep the coordinates of \(z_*+b\) outside \(P\). On each \(p\in P\) choose independently and uniformly the residue modulo \(p^{\lfloor\log_pN\rfloor}\). This defines a finite probability on child cylinders, all satisfying \(F_N\ge\Lambda-3\varepsilon_j\). No released prime is at most \(y\).

For \(K\le m\le y\), the conditional probability of each eligible level \(m\) cylinder is exactly \(L_K/L_m\). For \(y\le m\le N\) it is at most

\[
\frac{L_K}{L_y}\exp\!\left(-\sum_{\substack{p\in P\\p\le m}}\log p\right).
\tag{7}
\]

Indeed its residue modulo \(L_y\) determines \(b\) uniquely, and at least one independent first digit must then match per released prime up through \(m\).

These estimates give (1) at **every** intermediate level. For \(K\le m\le4K\), the parent bound (5) suffices since \(g(m)\le4g(K)\). For \(4K\le m\le y\), the prime number theorem gives \(\log(L_m/L_K)\ge m/2\) for all sufficiently large \(K\), uniformly in this range. For \(y\le m\le4y\), use \(L_K/L_y\le e^{-y/2}\), with \(g(m)\le4y/\log y\). For \(4y\le m\le N\), (3), (6), and (7) yield \(e^{-10g(m)}\) even before multiplying by the parent mass. This proves (5) again at \(N\).

Next choose a recovery level \(M>4N\). For Haar-almost every \(z\), \(F_M(z)\to\beta\) as \(M\to\infty\), by the existing translation theorem. There are finitely many occupied level \(N\) parents, each of positive Haar measure. We can therefore choose a single arbitrarily large \(M\) so that \(F_M\le\beta+1/j\) occupies at least half the Haar mass in **each** parent. Retain all its good level \(M\) children according to Haar probability conditioned on this event inside that parent. For \(N\le m\le M\), the conditional mass of a level \(m\) subcylinder is at most \(2L_N/L_m\), as well as at most one. For \(m\le4N\), (5) at \(N\) gives (1). For \(m\ge4N\), \(2L_N/L_m\le2e^{-m/2}\), which gives (1) and, at large \(M\), the stronger endpoint (5). This completes the induction. All uses of the lcm asymptotic occur over a fixed multiplicative separation; no growth is required between consecutive integer levels.

The compatible cylinder masses determine a Borel probability on \(G\). Its support lies in the compact intersection of the retained unions. Continuity of each finite \(F_N\) preserves every peak and recovery condition there. The finite-prefix lower bound gives \(\liminf F_N\ge\beta\) at all translations, and the definition of \(\Lambda\) gives \(\limsup F_N\le\Lambda\). The construction therefore puts the support in \(E\) and proves (1).

For the fixed-\(\alpha\) assertion, take a fixed \(\varepsilon<(\Lambda-\alpha)/4\), hence a fixed \(\gamma>0\). Repeat the induction with \(g(m)=c_\alpha\Phi(m)\) and \(10c_\alpha<c_0\gamma\), replacing (6) by this constant inequality. The remaining intermediate estimates hold because \(g(m)=o(m)\) and \(g(4K)\le5g(K)\) for all large \(K\).

## Metric consequence and scope

For \(x\ne x'\) let \(k(x,x')\) be the largest integer \(k\) with \(x\equiv x'\pmod{L_k}\). Use the ultrametric \(d(x,x')=1/k(x,x')\), with \(d(x,x)=0\). A closed ball of radius \(1/m\) is exactly a level \(m\) cylinder, even when consecutive lcms agree. Equation (1) bounds the mass of every sufficiently small ball by a constant times its radius to **any** fixed positive power. The mass distribution principle proves infinite Hausdorff dimension in this metric. With the ultrametric \(d_0(x,x')=e^{-k(x,x')}\), the same cylinder bound gives positive Hausdorff measure for the gauge \(h(e^{-m})=e^{-m/\log m}\), with monotone interpolation, by rounding radii to integer levels. It does not assert positive ordinary Hausdorff dimension in \(d_0\).

The earlier translation result establishes that \(E\) is comeager and gives the almost-everywhere convergence used for recovery. Comeagerness by itself gives no positive Hausdorff gauge measure. In either metric, cover a fixed countable dense set at stage \(j\) by open balls with diameters at most \(2^{-j}\) and total gauge cost at most \(2^{-j}\). The intersection of the resulting dense open sets is comeager and has gauge measure zero. The classical full-dimension theorems for Birkhoff-irregular points of shifts of finite type and hyperbolic models use different dynamical hypotheses. Here the prime-coordinate estimate (2) and its application to the singleton witness weights give the extra arithmetic information. [Translation dynamics](https://erdosproblems.ai/wiki/research/erdos_25/translation_dynamics) · [Barreira and Schmeling, *Sets of non-typical points have full topological entropy and full Hausdorff dimension*](https://www.wias-berlin.de/publications/wias-publ/run.jsp?number=299&template=abstract&type=Preprint&year=1996)

The theorem is conditional on a strict excess \(\Lambda>\beta\). It constrains the set of translations where a counterexample would occur and does not establish that any such excess exists.
