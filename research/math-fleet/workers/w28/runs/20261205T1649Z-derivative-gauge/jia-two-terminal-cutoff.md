# Two terminal primes and the finite-cutoff interval lower bound

For a compact \(K\subset(0,1)\) and \(20/39<t<1\), there are \(B,C,c>0\) such that for \(x\in K,\ h=1/H\) sufficiently small, \(P=H^t\), both events
\[
 0<\pm(\varphi(D)/D-x)\le h,\qquad D\le H^B
\]
have probability at least \(ch/(\log H)^C\) for \(D=\prod_{p\le P}p^{B_p}\) with independent bit probabilities \(1/p\). This proof uses a pair of terminal primes and Jia's published almost-all interval bound. It avoids a uniform prime estimate at the final inverse-prime location.

Aim at the midpoint \(z=x\pm h/2\). For a seed Euler ratio \(r>z\), put \(Q=r/(r-z)\). There is a finite collection of squarefree seeds supplying, uniformly in \(z\), a sufficiently large \(Q\), bounded above by a fixed constant, with every seed prime strictly below \(Q\). For each centre, multiply consecutive sufficiently late primes, stopping just before the next Euler factor would pass to or below the centre. The preceding ratio is strictly larger and its \(Q\) is at least the next prime. These strict inequalities relative to the last included prime persist in a neighborhood; compactness gives the finite choice. A common positive lower bound for all target ratios is understood.

Choose \(20/39<u_1<u_2<t\), and \(17/30<\theta_0<\theta_1<1\) so close to 1 that \(2-\theta_0<u_2/u_1\). Until first reaching \(Q\ge H^{u_1}\), branch over primes with \(Q^{\theta_0}\le p-Q\le Q^{\theta_1}\). The new inverse is
\[
 Q'=\frac{Q(p-1)}{p-Q}.
\]
It exceeds \(p\) and satisfies \(Q^{1+\delta}<Q'<Q^{u_2/u_1}\) for fixed \(\delta>0\) and a sufficiently large seed. Thus all stopped nodes satisfy \(H^{u_1}\le Q\le H^{u_2}\). Each path has polynomial denominator because successive logarithms grow by a fixed factor greater than one.

For the propagation of mass, \(\sum_p Q'/((p-1)Q)=\sum_p1/(p-Q)\gg_{\theta_0,\theta_1}1\): dyadic ranges of \(p-Q\) contribute \(\gg1/\log Q\) apiece by the short-interval PNT. If a range exceeds the upper exponent allowed by the PNT formulation, partition it into shorter permitted ranges. Since \(\log Q'/\log Q>1+\delta\), choose fixed \(A\) large enough that
\(\sum_p Q'(\log Q')^A/(p-1)\ge Q(\log Q)^A\). Iteration on this finite tree implies
\[
 \sum_{\rm stopped\ m} \frac{Q_m(\log Q_m)^A}{\varphi(m)}\gg1 .
\]

Fix a stopped node and choose all first primes \(p_1\in[5Q/4,3Q/2]\). Their number is \(\gg Q/\log Q\). Write \(r_1=r(1-1/p_1)\) and \(Q'=Q(p_1-1)/(p_1-Q)\); thus \(Q'\asymp Q\), \(Q'>p_1\), and on this range
\[
 |dQ'/dp_1|=Q(Q-1)/(p_1-Q)^2\ge3
\]
for large \(Q\). With a sufficiently small absolute \(c_0>0\), every \(p_2\in[Q',Q'+T]\), \(T=c_0 hQ^2\), gives a final hit: \(0\le r_1(1-1/p_2)-z=r_1(p_2-Q')/(p_2Q')<h/4\). All final primes are \(O(H^{u_2})<P\).

Choose \(1/20<\sigma<2-1/u_1\), and \(\ell=\lceil10(6Q)^\sigma\rceil\). Since \(T/\ell\) grows as a fixed positive power of \(Q\), use consecutive slices indexed by \(0\le j<T/(2\ell)\). At the integral starting points
\[
 n(p_1)=\lceil Q'(p_1)\rceil+j\ell
\]
Jia's theorem gives \(\gg Q^\sigma/\log Q\) primes in \((n,n+n^\sigma)\), with at most \(O(Q/\log^3 Q)\) exceptional integers in the encompassing fixed number of dyadic intervals. For fixed \(j\), the map \(p_1\mapsto n(p_1)\) is injective by the displayed derivative. Therefore each slice has \(\gg Q/\log Q\) good first primes. The terminal intervals are disjoint for successive \(j\) at a fixed \(p_1\), and they are inside \([Q',Q'+T]\). Summation gives \(\gg QT/(\log Q)^2\) ordered pairs. Their total insertion odds are \(\gg T/(Q(\log Q)^2)\gg hQ/(\log Q)^2\).

All full patterns are distinct, since the stopped prefixes form a prefix-free tree and the two terminal primes are larger and increasing. Multiplying the stopped-node odds by the terminal lower bound, and summing with the tree estimate, yields \(\gg h/(\log H)^{A+2}\). The common Mertens factor \(\prod_{p\le P}(1-1/p)\gg1/\log H\) proves the assertion. The two extra primes preserve a fixed polynomial denominator bound.

**Prime inputs.** C. Jia, *Almost all short intervals containing prime numbers*, Acta Arithmetica 76 (1996), 21–84, [DOI](https://doi.org/10.4064/aa-76-1-21-84), gives the lower bound of the proper order for all except \(O_A(X/\log^A X)\) integral starting points at exponent \(1/20+\varepsilon\). L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3, [DOI](https://doi.org/10.4007/annals.2026.203.2.6), supplies the short-interval PNT at the nonterminal branches.
