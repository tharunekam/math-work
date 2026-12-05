# Unconditional entropy of order below one in signed Euler-prefix windows

Let \(x\in(0,1)\), \(H\to\infty,\ \alpha=30/43<t<1,\ P=H^t\), and let \(D=\prod_{p\le P}p^{B_p}\) with independent bits of means \(1/p\). Condition on either signed event \(E=\{0<\pm(\varphi(D)/D-x)\le1/H\}\); denote the conditional finite distribution by \(Q_H\). At every such \(x\), without any differentiability assumption,
\[
 \mathcal H_0(Q_H)\sim\pi(P)\log 2,\qquad
 \mathcal H_q(Q_H)\sim
 \frac{P^{1-q}}{(1-q)^2\log P}\quad(0<q<1\ \text{fixed}). \tag{1}
\]
These equal the leading entropies of the entire unconditioned bit vector. Thus low-order Rényi divergence or a superpolynomial number of distinct finite hits alone gives no criterion at \(3/4\), \(5/8\), or any other interior centre. The distribution of *conditional probability mass* over those hits remains material.

## Completing all patterns on high primes

Prescribe an arbitrary subset \(T\) of the primes in \([P/\log P,P]\), and write \(f_T=\prod_{p\in T}(1-1/p)\). Uniformly, \(1-f_T=o(1)\), since the sum of reciprocal primes in this entire interval is \(O(\log\log P/\log P)\) by partial summation with the PNT upper bound. Let \(z=(x\pm1/(2H))/f_T\). Then \(z=x+o(1)\) uniformly and stays in a compact subset of \((0,1)\).

We can fix a single seed with ratio \(r>x\), whose inverse \(Q=r/(r-x)\) is arbitrarily large and strictly exceeds its largest prime factor. Start with the product 1 and multiply consecutive late prime factors \(1-1/p\), stopping just before the first factor that would take the product to or below \(x\). The prime at that next step satisfies \(p\le Q\) and exceeds every prime already used. Starting late ensures \(Q\) is large, and the divergent sum of reciprocal primes ensures stopping. For \(z=x+o(1)\) the seed still has \(r>z\), its revised \(Q=r/(r-z)\) still exceeds all used primes, and \(Q\) stays in a fixed bounded interval at a sufficiently large height.

Choose \(\alpha<u_1<u_2<t\) and \(1<\lambda<\min(u_2/u_1,43/30)\); set \(\theta=2-\lambda>17/30\). While \(Q<H^{u_1}\), insert a prime \(p\) in \(Q+[Q^\theta,2Q^\theta]\). Its existence follows from the short-interval PNT of Guth–Maynard with a fixed exponent margin. The updated positive inverse is
\[
 Q_{\rm new}=\frac{Q(p-1)}{p-Q}\asymp Q^\lambda .
\]
For a sufficiently large seed, \(Q_{\rm new}>p\) and \(Q_{\rm new}\ge Q^{(1+\lambda)/2}\). Thus the primes remain distinct, the procedure stops, and at stopping \(H^{u_1}\le Q\le CH^{\lambda u_1}<H^{u_2}\). The product of the primes used so far is at most \(H^{O(1)}\): the logarithms of successive \(Q\)'s grow by at least a fixed factor \(>1\), and the inserted primes are at most \(2Q\).

The last factor can use a prime \(p\) in \([Q,Q+c Q^2/H]\) for a sufficiently small absolute \(c>0\). This interval has length exceeding \(Q^{17/30+\eta}\) for some \(\eta>0\), since \(2-1/u_1>17/30\), and has length \(o(Q)\) since \(u_2<1\). The same prime theorem applies; for lengths beyond its stated \(Q^{0.99}\) upper range, take a shorter subinterval. Then
\[
 0\le r(1-1/p)-z=r(p-Q)/(pQ)\le c/H .
\]
Multiplication by \(f_T\le1\) places the ratio strictly in the chosen half-window on either side of its midpoint. This last prime exceeds all previously used ones and is at most \(2H^{u_2}\). We have obtained a squarefree completion \(d(T)\le H^C\) with all its primes below \(P/\log P\), for a constant \(C\) independent of \(H,T\). For the intermediate greedy step, exponents \(\theta>0.99\) can likewise use a shorter PNT interval contained in the required interval.

## Entropy

The integers \(m(T)=d(T)\prod_{p\in T}p\) are distinct because their high-prime patterns differ. They give at least \(2^{\pi(P)-\pi(P/\log P)-1}\) hits. All configurations together number \(2^{\pi(P)}\), proving the first formula in (1). Distinct squarefree configurations also give distinct Euler ratios, by canceling common factors and inspecting the largest remaining prime.

Let \(w(m)=V(P)/\varphi(m)\) denote the unconditional mass, where \(V(P)=\prod_{p\le P}(1-1/p)\asymp1/\log P\). Uniformly,
\[
 w(m(T))\ge H^{-C'}\prod_{p\in T}(p-1)^{-1}.
\]
The empty pattern gives \(\Pr(E)\ge H^{-C'}\). For \(0<q<1\), sum over all \(T\) for the lower bound and over all unrestricted configurations for the upper bound. Since \(Q_H(m)=w(m)/\Pr(E)\) on hits, this gives
\[
 H^{-qC'}\prod_{P/\log P<p\le P}(1+(p-1)^{-q})
 \ \le \sum_m Q_H(m)^q
 \ \le H^{qC'}\prod_{p\le P}(1+(p-1)^{-q}).
\]
Taking logarithms, both sides are asymptotic to \(P^{1-q}/((1-q)\log P)\) by partial summation and the PNT, since \(\log(1+(p-1)^{-q})\sim p^{-q}\) and the lower cutoff removes a negligible fraction. Dividing by \(1-q\) proves (1).

The argument does not show how much *probability* the many high-pattern completions carry. In particular it gives neither an entropy bound of Shannon order strong enough to decide a derivative nor a polynomial list that captures the signed probability to within \(o(1)\).

**Prime input.** L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3, [DOI](https://doi.org/10.4007/annals.2026.203.2.6).
