# The largest prime divisor of a true joint covering period

Let an inclusion-minimal full cover use distinct odd characteristics with joint *true* Fibonacci pair period \(D\). Fix a prime \(q\ge7\) dividing \(D\), put \(e=v_q(D)\), and let \(K_q\) count only the primes \(p\) with \(v_q(T_p)=e\). For \(d>0\), write \(G_d=\gcd(F_d,F_{d+1}-1)\).

The archived private-grid argument in [SublinearPeriodBound.md](../../matching-density/SublinearPeriodBound.md) gives \(q^4\le8000K_q^3\). Indeed the \(q^2\)-point grid is disjoint from every nontop characteristic. Every term in its union bound is indexed by a top characteristic. The previously used elementary estimate for \(q<512\) is also a bound on top-layer characteristics, by the same grid. The argument applies in both parity strata. It requires a genuinely minimal full cover and cannot be transferred to an arbitrary finite-sample cover.

For \(N_q=\min\{n\in\mathbb N:8000n^3\ge q^4\}\),
\[
 \prod_{i=1}^{N_q}\left(2\lceil i/2\rceil q^e-1\right)
 \;\le\; \prod_{p:\,v_q(T_p)=e}p
 \;\le\; G_D/G_{D/q}.
\]
To see the right inequality, the Fibonacci pair returns modulo \(p\) at time \(d\) precisely when \(p\mid G_d\). A return modulo an integer is also a return at every multiple of that time by iterating the state matrix. Thus \(G_{D/q}\mid G_D\). A prime \(p\) in the displayed layer divides \(G_D\) and is coprime to \(G_{D/q}\). Their product divides the quotient, since the characteristics are distinct.

For the left inequality, \(p\ne5\) since \(T_5=20\). The Fibonacci pair period divides \(p-1\) in the split case and \(2(p+1)\) in the nonsplit case. Thus \(q^e\mid p-1\) or \(q^e\mid p+1\). Both primes are odd, hence \(p=2m q^e\pm1\) for a positive integer \(m\). Each \(m\) accounts for at most two distinct characteristics. The \(i\)-th smallest has the indicated lower bound. Additional verified finite-grid estimates on \(K_q\) may be substituted for \(N_q\).

For \(D=2m\), one has \(G_D=F_m\) if \(m\) is even, and \(G_D=L_m\) if \(m\) is odd. In the even case use \(F_{2m}=F_mL_m\), \(F_{2m+1}-1=F_mL_{m+1}\), and coprimality of consecutive Lucas numbers. In the odd case use \(F_{2m+1}-1=L_mF_{m+1}\) and coprimality of consecutive Fibonacci numbers. These addition formulas follow from Cassini or Binet. For \(\phi=(1+\sqrt5)/2\), induction or Binet gives
\[
\phi^{m-2}\le G_{2m}\le 2\phi^m,\qquad
G_D/G_{D/q}\le 2\phi^2\,\phi^{D(1-1/q)/2}.
\]
Consequently
\[
D\ge\frac{2}{(1-1/q)\log\phi}
\left(\sum_{i=1}^{N_q}\log(2\lceil i/2\rceil q^e-1)-\log(2\phi^2)\right).
\]
In particular the largest prime divisor of \(D\) is \(O((D/\log D)^{3/4})\) as the joint period grows. For example, \(N_q\ge q^{4/3}/20\), so \(q^{4/3}\log q\ll D\). If \(q\le\sqrt D\) the stated bound is immediate, otherwise \(\log q\ge(\log D)/2\). This arithmetic restriction uses the size of the Fibonacci state gcd, independently of numerical searches over short shifts.

There is also an asymptotic refinement. Put \(C=3\sqrt[3]{32}\). The same curve bound is \(H_p\le\max(Cq^{2/3},48q^2/p)\). For \(p< (48/C)q^{4/3}\) the parametrization \(p=2mq\pm1\) gives \(\sum 1/p=O((\log q)/q)\), uniformly over the selected characteristics. The other terms satisfy \(H_p\le Cq^{2/3}\). Thus \(q^2\le C K_q q^{2/3}+O(q\log q)\), or \(K_q\ge(1-o(1))q^{4/3}/C\). The ordered product contains the factorials \(\lfloor K_q/2\rfloor!\) and \(\lceil K_q/2\rceil!\) as lower bounds after extracting \(q^{eK_q}\). For fixed \(e\ge1\), as \(q\to\infty\),
\[
D\ge \left(\frac{2(e+4/3)}{3\sqrt[3]{32}\log\phi}-o(1)\right)q^{4/3}\log q .
\]
