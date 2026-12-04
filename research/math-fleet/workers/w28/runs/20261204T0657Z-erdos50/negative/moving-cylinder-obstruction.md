# Moving prime cylinders at a differentiability point

**Status.** These are research deductions, with a direct proof on paper. They do not settle Erdős 50. The November 30 Left to Solve note records the necessary condition that the liminf of the expression in (1) be positive. The moving-interval argument below gives divergence. No assertion of literature priority is made.

Let \(\mu\) be the limiting measure of \(\varphi(n)/n\), and \(F\) its continuous distribution function. Equivalently, \(\mu\) is the law of \(X=\prod_p (1-1/p)^{B_p}\), where the \(B_p\) are independent with \(\Pr(B_p=1)=1/p\). The representation follows by independence at any finite prime cutoff (CRT) and the uniform tail mean bound \(\sum_{p>Y}p^{-2}\). Indeed, \(0\le \prod_{p\le Y}(1-1/p)^{B_p}-X\le\sum_{p>Y}B_p/p\). The corresponding empirical tail mean for integers up to \(N\) is at most \(\sum_{p>Y}p^{-2}\), since \(\lfloor N/p\rfloor/N\le1/p\).

**Proposition.** If \(x\in(0,1)\) and \(F\) has any finite derivative at \(x\), then

\[
\tag{1}
\lim_{\substack{m\to\infty\\m\ {\rm squarefree}}}
(\log m)\,|mx-\varphi(m)|=+\infty .
\]

Suppose infinitely many squarefree \(m\) violate (1) with a common upper bound \(A\). Set \(H=1/(m\log m)\), \(r=\varphi(m)/m\), and \(Y=m^2\). Then \(|r-x|\le AH\). The event that the selected primes through \(Y\) are exactly those dividing \(m\) has probability

\[
w_m(Y)=\prod_{p\le Y}(1-1/p)\,\prod_{p\mid m}(p-1)^{-1}
=\frac{1}{\varphi(m)}\prod_{p\le Y}(1-1/p)\gg H .
\]

Here the absolute lower bound follows by Mertens' theorem and \(\varphi(m)\le m\). Given that event, the mean additional loss \(r-X\) is at most \(\sum_{p>Y}p^{-2}\le1/Y\), so at least half the event lies in \(J=[r-2/Y,r]\). Therefore \(\mu(J)\gg H\).

Both endpoints of \(J\) lie \(O(H)\) from \(x\), whereas \(|J|=o(H)\). Differentiability at \(x\) gives \(F(s)=F(x)+d(s-x)+o(H)\) uniformly for \(|s-x|\le (A+1)H\). Subtract the expansions at the endpoints and use continuity to obtain \(\mu(J)=o(H)\), a contradiction. The proof excludes finite zero derivative as well as finite positive derivative on this exceptional set.

**Collective version.** Fix \(K>1\). Suppose \(H_j\downarrow0\), \(Y_j=\lceil H_j^{-K}\rceil\), and \(J_j\) are intervals of length \(o(H_j)\) within distance \(O(H_j)\) of \(x\). Put \(P(Y)=\prod_{p\le Y}p\). Finite differentiability implies

\[
\sum_{\substack{m\mid P(Y_j)\\ \varphi(m)/m\in J_j}}\frac1{\varphi(m)}
=o\!\left(H_j\log(1/H_j)\right).
\]

The cylinders for distinct \(m\mid P(Y_j)\) at the common cutoff are disjoint. At least half of each selected cylinder lands in the same interval obtained by extending \(J_j\) to the left by \(2/Y_j=o(H_j)\). Sum the masses before applying the two-endpoint expansion and Mertens' lower bound. This holds for all moving locations, without presuming a positive derivative implies any concentration lower bound in an interval of vanishing relative length.

**Scope.** At a nonattained rational \(x=a/b\) in lowest terms, \(|mx-\varphi(m)|\ge1/b\), so the single-cylinder test is automatic. The collective statement can cover individual atoms of smaller weight when they cluster. A universal proof would still need a mechanism forcing a cluster violating the estimate at a proposed positive-density point, or a macroscopic deficit in a neighboring window. Neither is established here.

**Quantifiers and constants.** The precise limit means that for every real \(A>0\) there is an \(M\) such that every squarefree positive integer \(m\ge M\) satisfies \((\log m)|mx-\varphi(m)|>A\). Equivalently use the filter \({\tt atTop}\sqcap{\tt principal}\{m:\mathbb N\mid m>0\ \wedge\ {\tt Squarefree}\ m\}\) and target \({\tt atTop}\) on the reals. For all sufficiently large \(Y\), Mertens gives \(\prod_{p\le Y}(1-1/p)\ge e^{-\gamma}/(2\log Y)\). Thus at \(Y=m^2\) the interval in the proof has mass at least \(e^{-\gamma}H/8\). The use of closed intervals is harmless since Schoenberg's distribution is continuous. Alternatively take the slightly larger half-open interval \([r-3/Y,r+1/Y)\) and use \(\Pr(r-X\le2/Y)\ge1/2\). This last convention converts directly to the strict CDF \(F(b)-F(a)=\Pr(a\le X<b)\) and does not require atomlessness at the moving endpoints.

**An example at the boundary of the preceding single-cylinder condition.** Start with a squarefree \(Q_1\ge 6\), and for each \(j\) choose the smallest prime \(p_{j+1}\ge Q_j\log Q_j\), then set \(Q_{j+1}=Q_jp_{j+1}\). Put \(r_j=\varphi(Q_j)/Q_j\) and \(x=\lim r_j\). The prime number theorem gives \(p_{j+1}\sim Q_j\log Q_j\). The successive primes grow at least quadratically eventually, so the product defining \(x\) converges to a positive number and
\[
r_j-x = r_j(1/p_{j+1}+O(1/p_{j+1}^2)),\qquad
Q_j\log Q_j(r_j-x)\to x.
\]
Indeed \(Q_{j+1}\log Q_{j+1}/p_{j+1}^2\to 2\), so eventually \(p_{j+2}\ge p_{j+1}^2\) and the reciprocal tail after \(p_{j+1}\) is \(O(p_{j+1}^{-2})\). The limit \(x<1\) is irrational: if it were \(a/b\), the nonzero integers \(b\varphi(Q_j)-aQ_j\) would tend to zero. The finite-derivative conclusion fails at this \(x\) by (1); indeed the same argument excludes any finite *right* derivative, since both moving endpoints are to the right of \(x\) eventually. This sequence alone has a strictly positive normalized approximation error in the limit. Other denominator sequences could approximate this same \(x\) more closely; this example makes no claim to exclude that possibility.

**Literature comparison.** Toulmonde, *Acta Arithmetica* 121 (2006), Theorem 1 applies to \(t=\varphi(m)/m\) with \(m\le\varepsilon^{-1/8}\), compares the left increment to \(K(t)\) times the endpoint increment and has an additive error \(O(\exp[-\frac15\sqrt{\log(1/\varepsilon)\log\log(1/\varepsilon)}])\). Taking a fixed-power microscopic width \(\varepsilon=m^{-K}\), \(K\ge 8\), leaves that stated error larger than \(1/(m\log m)\). The paper's fixed-\(m\) asymptotic does not justify interchanging the two limits in this argument. The elementary conditional-cylinder lower bound above is the input used at moving \(m\). Erdős's 1939 paper, assertion (I) on p. 725, explicitly invokes Mertens' product asymptotic while proving the singularity theorem by concentrating a *global* positive mass on unions of short intervals. Its estimates do not assert such concentration relative to the total mass near every fixed \(x\).

[Toulmonde, full text](https://www.impan.pl/shop/en/publication/transaction/download/product/83896) · [Erdős, American Journal of Mathematics 61 (1939), 722–725](https://www.renyi.hu/~p_erdos/1939-11.pdf) · [Tenenbaum and Toulmonde, starting with Schoenberg's theorem](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf)

**Direct density proof of the only arithmetic estimate needed.** This formulation works directly from the Lean hypothesis that \(F(c)\) is the density for strict inequality, without using a formalized theorem about Schoenberg's limiting distribution. For each fixed integer \(Y\ge2\) and squarefree \(m\) supported on primes at most \(Y\), let \(A\) be the periodic condition on the positive integers \(n\) requiring \(p\mid n\) exactly when \(p\mid m\) for all \(p\le Y\). CRT gives \(d(A)=w_m(Y)\) and \(d(A\cap p\mathbb N)=w_m(Y)/p\) for each \(p>Y\). For \(T\ge Y\), the mean of
\[
{\bf1}_A(n)\sum_{Y<p\le T,\ p\mid n}1/p
\]
therefore tends to \(w_m(Y)\sum_{Y<p\le T}p^{-2}\). At every finite sample bound \(N\), the mean of the leftover nonnegative sum for \(p>T\) is at most \(\sum_{p>T}p^{-2}\): omit \({\bf1}_A\) and use \(\lfloor N/p\rfloor/N\le 1/p\). Taking \(N\to\infty\) then \(T\to\infty\) proves that the full weighted mean is \(w_m(Y)\sum_{p>Y}p^{-2}\le w_m(Y)/Y\). On \(A\),
\[
0\le r-\varphi(n)/n\le\sum_{p>Y,\ p\mid n}1/p.
\]
Markov's inequality gives upper density at most \(w_m(Y)/2\) for the integers in \(A\) where the loss exceeds \(2/Y\). Whenever \(0\le r-3/Y<r+1/Y\le1\), it follows that
\[
F(r+1/Y)-F(r-3/Y)\ \ge\ \tfrac12 w_m(Y).
\]
The left-hand side is the density in the half-open interval \([r-3/Y,r+1/Y)\), which contains every good integer, including every realization of equality in the tail estimate. All large \(m\) in the proposed approximating sequence satisfy the displayed endpoint restriction.

**Elementary replacement for Mertens' theorem.** Only a one-sided constant is needed. For an integer \(Y\ge2\) one has \(\sum_{p\le Y}\log(p)/p\le 2\log Y\). Indeed, \(\lfloor Y/p\rfloor\ge Y/(2p)\) for \(p\le Y\), whereas \(\prod_{p\le Y}p^{\lfloor Y/p\rfloor}\) divides \(Y!\le Y^Y\). Assign independent geometric random variables \(V_p\) at the finitely many \(p\le Y\) with \(\Pr(V_p=j)=(1-1/p)p^{-j}\) for \(j\ge0\), and put \(D=\prod_{p\le Y}p^{V_p}\). Then \(\mathbb E\log D=\sum_{p\le Y}\log p/(p-1)\le 4\log Y\). At least half of the mass lies at \(D\le Y^8\). Unique factorization makes \(\Pr(D=n)=\prod_{p\le Y}(1-1/p)/n\) for integers supported on these primes. Summing and bounding the harmonic sum gives
\[
\prod_{p\le Y}(1-1/p)\ \ge\ \frac1{2(1+8\log Y)}.
\]
This elementary estimate suffices for all the cylinder lower bounds and divergence in (1). Its geometric exponents belong only to this proof of the product estimate; the totient law itself uses Bernoulli prime-divisibility bits.
