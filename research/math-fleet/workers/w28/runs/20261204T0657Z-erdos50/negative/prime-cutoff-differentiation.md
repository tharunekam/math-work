# An exact finite-prime criterion for differentiation

Let \(0<x<1\). Let \(B_q\) be independent Bernoulli variables of mean \(1/q\) indexed by primes, \(X=\prod_q(1-1/q)^{B_q}\), and let \(F(t)=\Pr(X<t)\) be the continuous totient-ratio distribution. For a prime \(p\), write \(R_{p-}=\prod_{q<p}(1-1/q)^{B_q}\), and write \(F_{p-},F_p\) for the strict distribution functions of the products before and after the prime \(p\). At an arbitrary real cutoff \(P\), the notation \(F_P\) includes primes \(q\le P\). Define two explicit finite sums
\[
J_p^+(x)=p\Pr\!\left(x\le R_{p-}<xp/(p-1)\right),\qquad
J_p^-(x)=p\Pr\!\left(x(1-1/p)\le R_{p-}<x\right).
\tag{1}
\]
Each prefix pattern \(d\mid\prod_{q<p}q\) has value \(\varphi(d)/d\) and probability \(M_{p-}/\varphi(d)\), where \(M_{p-}=\prod_{q<p}(1-1/q)\). Thus at rational \(x\) these tests use only exact rational arithmetic.

**Criterion.** For finite \(d\), one has \(F'(x)=d\) if and only if both \(J_p^+(x)\to xd\) and \(J_p^-(x)\to xd\) through all primes. The test requires no prior density bound. More generally, finite limits \(L_+,L_-\) imply the respective right and left derivatives \(L_+/x,L_-/x\).

**Jump identity.** Conditioning on \(B_p\) gives \(F_p(t)-F_{p-}(t)=p^{-1}\Pr(t\le R_{p-}<tp/(p-1))\). Thus \(J_p^+(x)\) is \(p^2\) times the jump in the prefix distribution function at the fixed coordinate \(x\), and \(J_p^-(x)\) is \(p^2\) times that jump at \(x(1-1/p)\). Half-open intervals in (1) apply even when a finite prefix hits an endpoint.

**Bounded jumps imply a density bound.** Write \(B(x,t)=[x-t,x+t]\), \(D(t)=\Pr(X\in B(x,t))/t\), and \(U_p=\sum_{q\ge p}B_q/q\). Then \(R_{p-}\ge X\), \(R_{p-}-X\le U_p\), and \(U_p\) is independent of \(R_{p-}\). Chebyshev's prime-counting upper bound and dyadic summation give
\[
\mathbb E U_p\ll 1/(p\log p),\qquad
\mathbb E U_p^2\le(\mathbb E U_p)^2+\sum_{q\ge p}q^{-3}\ll 1/(p^2\log p).
\tag{2}
\]
Suppose both expressions in (1) are bounded. For every sufficiently small \(h>0\) choose a prime \(p\sim x/(4h)\), by the prime number theorem. The intervals in (1) cover \(B(x,2h)\) strictly at the outer endpoints. Hence \(\Pr(R_{p-}\in B(x,2h))\ll_x h\). On a hit \(X\in B(x,h)\), all remaining prefixes satisfy \(R_{p-}>x+2h\). In the band \(2^jh<R_{p-}-x\le 2^{j+1}h\) for \(j\ge1\), a hit requires \(U_p\ge 2^{j-1}h\), with probability \(O_x(4^{-j}/\log p)\) by (2). The total prior weight of the band is at most \(2\Pr(X\in B(x,2^{j+2}h))\): indeed the independent event \(U_p\le h\) has probability at least \(1/2\) for large \(p\). Consequently
\[
D(h)\le C_x+\frac{C'_x}{\log(1/h)}\sup_{t\ge 2h}D(t).
\tag{3}
\]
Here the summable remainder is bounded by summing \(4^{-j}2^{j+2}\). Choose \(h_0\) so the coefficient is at most \(1/2\) for \(h\le h_0\). The quantity \(D(t)\) is bounded for \(t\ge h_0\) by \(1/h_0\). On the successive dyadic intervals descending from \(h_0\), (3) bounds it by \(\max(2C_x,1/h_0)\) uniformly. This proves finite upper local density.

**The prefix and final laws agree in the rescaled vague limit.** Now take any finite upper bound on \(D(t)\). Let \(T\to\infty\), and take primes \(p\asymp T\). For each compactly supported Lipschitz function \(\psi\),
\[
T\left|\mathbb E\psi(T(R_{p-}-x))-\mathbb E\psi(T(X-x))\right|\ll_{x,\psi,p/T}1/\log T.
\tag{4}
\]
Indeed let \(L\) contain the scaled support in \([-L,L]\). The prefix probability of \(B(x,L/T)\) is \(O_L(1/T)\), using independence and \(U_p\le1/T\) with probability at least \(1/2\). Hence the expectation of \(U_p\) on that prefix event is \(O(1/(T^2\log T))\). On the event \(X\in B(x,L/T)\), delete a marked prime \(q\ge p\). Independence gives
\[
\mathbb E\big[B_q\mathbf1_{X\in B(x,L/T)}\big]
=\frac1{q-1}\mathbb E\big[(1-B_q)\mathbf1_{X(1-1/q)\in B(x,L/T)}\big].
\]
The indicator on the right forces \(|X-x|\le L/T+1/q\ll1/T\). Multiplying by \(1/q\), summing, and using (2) gives the same \(O(1/(T^2\log T))\) bound for the expectation of \(U_p\) on the final-law event. Outside both events the two test values vanish. Lipschitz continuity now gives (4).

**Identification of both derivatives.** For a point of finite derivative, the rescaled measures \(T\Pr(T(X-x)\in\cdot)\) converge vaguely to \(d\,dt\) and their masses are locally uniformly bounded. By (4) the same holds for the prefix with \(p=T\). The rescaled endpoints in (1) converge to \(0,\pm x\), all continuity points of the limiting measure. This proves the forward implication.

Conversely, boundedness of both limits first gives the density bound by (3). Any sequence \(T_j\to\infty\) then has a subsequence whose rescaled final laws converge vaguely to a locally finite measure \(\nu\). The uniform bound on \(D\) implies \(\nu(\{0\})=0\). For any \(t>0\) with \(\nu(\{t\})=0\), take primes \(p_j\sim xT_j/t\). Equation (4) makes their prefix laws, rescaled by \(T_j\), converge to the same \(\nu\). The interval for \(J_{p_j}^+\) in rescaled coordinates is \([0,xT_j/(p_j-1))\). It follows that
\[
\nu([0,t])=\lim_j (T_j/p_j)J_{p_j}^+(x)=tL_+/x .
\]
The analogous argument on the negative half-line gives \(\nu([-t,0])=tL_-/x\) whenever \(\nu(\{-t\})=0\). By density of continuity points, these identities determine \(\nu\) everywhere, with constant densities \(L_+/x\) and \(L_-/x\) on the respective half-lines. They hold for all subsequential limits, giving the asserted one-sided derivatives and the criterion.

**Rate for the cutoff at the point.** Since \(X\) has a continuous law, the cutoff distribution tends to \(F\). Telescoping the nonnegative jumps yields the exact identity and its derivative consequence
\[
F(x)-F_P(x)=\sum_{p>P}\frac{J_p^+(x)}{p^2}
=\frac{xd+o(1)}{P\log P}\quad\text{if }F'(x)=d .
\]
The last step uses \(\sum_{p>P}p^{-2}\sim 1/(P\log P)\). The displayed rate alone averages the jumps and need not determine their unaveraged limits.

**Remaining arithmetic question.** To exclude a finite positive derivative it suffices, and is necessary, to rule out simultaneous convergence of the two finite sums (1) to one positive constant. Their numerator weights remain unrestricted over high-denominator prefixes. No oscillation estimate strong enough to rule out these two limits has been proved here.

[Primary source for the Euler-product law, equation (2)](https://tenenb.perso.math.cnrs.fr/PPP/note-distr-add.pdf)

**A positive-series test at rational centres.** Let \(x=a/b\) be nonattained, and write \(k_m=b\varphi(m)-am\), \(A_m=b\varphi(m)/k_m\) for squarefree \(m\) with \(k_m>0\). Put \(P^+(1)=1\). Tonelli gives the identity in \([0,\infty]\)
\[
\sum_p\frac{J_p^+(x)}p
=\sum_{m:\,k_m>0}\frac1{\varphi(m)}
       \sum_{P^+(m)<p<A_m} M_{p-}.
\]
The inner condition is exactly \(x\le \varphi(m)/m<xp/(p-1)\), with a strict upper bound on \(p\). By Mertens and the prime-counting upper bound, \(\sum_{p\le A} M_{p-}\ll A/\log^2(2A)\). Therefore a positive finite derivative requires
\[
\sum_{\substack{m\;\mathrm{squarefree},\ k_m>0\\P^+(m)<A_m}}
\frac{1}{k_m\log^2(2A_m)}=\infty .
\]
Indeed the left side of the identity already diverges as the sum of positive terms asymptotic to \(xd/p\). Thus convergence of this arithmetic series at a rational centre rules out a finite positive derivative there. It remains to prove convergence or otherwise control its divergence. In particular a few isolated returns to defect one, however large the individual rise relative to a parent, do not by themselves decide this sum.
