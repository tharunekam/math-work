# Consecutive selected primes and an unrestricted rational-window upper

Use the ordinary independent prime bits, \(R_n=\phi(n)/n,\ X=\prod_p(1-1/p)^{B_p}\), fixed reduced \(x=a/b\in(0,1)\), \(h=1/H,\ L=\log H,\ \lambda=\log L\). A hit is \(|X-x|\le Dh\) at a nonattained rational or \(0<X-x\le Dh\) at any rational. For every \(c<9/100\),
\[
 \Pr(\mathrm{hit})\ll_{x,D,c}H^{-1/2}(\log H)^{-c}.                            \tag{1}
\]
This also holds uniformly for every finite prime prefix through \(Z\le H^A\) at fixed \(A>0\). The reciprocal sum over first crossings strictly below \(x\) with largest prime \(>P\) is \(O(P^{-1/2}(\log P)^{-c})\). Earlier W28 rational-farey-rank-log-saving.md obtained every \(c<\frac12\max_{0<\theta<1}(1+\theta-2^\theta)\), in particular \(1/25\). We retain its divisor argument and price the arrangement of the selected primes. These results include \(3/4\) and \(5/8\); a first-derivative verdict remains open.

## The deterministic consecutive-pair charge

For ordered consecutive selected primes \(p<q\) in an interval use the charge \(\log M(\log p/\log q)\), \(M(u)=\min(2,(1-u)^{-1})\), \(M(1)=2\). Denote their sum by \(S\). Let \(v\) be the prime product selected through a lower cutoff \(Y\), and \(n\) the selected label through an upper cutoff, \(k=\omega(n)\le K\). Suppose \(|R_n-x|\le\Delta\) and all ordered prefix ratios differ from \(x\), as holds in both window conventions. Set \(E_0=(2b\Delta)^{-1}\). Then \(n\ge2E_0\). For each initial product \(w<E_0\) with next prime \(p\), rational separation gives \(1/(bw)\le\Delta+K/p\), so \(p\le2bKw\). Write \(A_i=\log(2bKvp_1\cdots p_i)\), starting at the lower cutoff. Before the first crossing of \(E_0\), \(\log p_i\le A_{i-1}\) and, if the next prime is needed to reach the crossing, \(\log p_{i+1}\le A_i\). Hence
\[
 A_i/A_{i-1}\le\min\{2,(1-\log p_i/\log p_{i+1})^{-1}\}.
\]
At the last step use just 2. Summing logarithms and including subsequent nonnegative terms gives
\[
 S\ge\log\frac{\log E_0}{\log v+\log(2bK)}-\log2.                              \tag{2}
\]
For \(v\ge E_0\) the bound is immediate.

For full hits choose the upper cutoff \(H^\tau,\ 0<\tau\le1\) fixed and \(Y=L^a,\ 0<a<1\). Except on ordinary mass \(O(H^{-B})\) for any desired fixed \(B\), the prefix has \(K=O_B(L)\) and misses \(X\) by \(O_B(L/H^\tau)\). Use the exponential moment of the count and \(\mathbb E\exp(H^\tau A/2)\ll1\) for the omitted log loss \(A\), by \(w_p=\log(p/(p-1))\le2/p\). Thus on hits,
\[
 S\ge(1-a)\lambda-O_{x,D,\tau,a,B}(1).                                         \tag{3}
\]
There is no rank restriction on this event. On the ordinary law \(\mathbb E S=(1/2+o(1))\lambda,\ \operatorname{Var}S=O(\lambda)\). Given a selected \(p\), the next selected prime \(Q>p\) exists a.s. Mertens' product formula gives \(U_p=\log p/\log Q\Rightarrow\mathrm{Uniform}[0,1]\) since \(\Pr(U_p\le t)\) is the zero-bit product through \(p^{1/t}\), up to the endpoint convention. The mean charge tends to
\(\int_0^{1/2}-\log(1-u)\,du+\frac12\log2=1/2\).
Sum using weights \(1/p\): primes \(p>(H^\tau)^{1/R}\) have bounded harmonic weight for fixed \(R>2\), and below that threshold the lost charge if \(Q>H^\tau\) is at most \(\log M(1/R)\). Let \(H\to\infty\) and then \(R\to\infty\). Resampling a bit changes at most two new charges and one deleted charge, of total change in absolute value \(\le2\log2\); Efron–Stein gives the variance bound using \(\sum1/p\ll\lambda\).

For \(a<1/2\), the statistic separates hit-conditioned and ordinary masks in total variation tending to one when the actual hit probability is bounded below by a fixed power of \(1/H\). The latter follows for a fixed signed interval of positive length from W28 rough-signed-window-cost.md, which gives \(\gg h/L^C\). No derivative assumption is needed. Also if \(\log Y=o(\lambda)\) and the rank at a fine hit is \((1/\log2+o(1))\lambda\), (2) shows all but \(o(\lambda)\) adjacent pairs in the range satisfy \(q\le p^{2+\eta}\) for every fixed \(\eta>0\), since each exception loses a fixed amount from the maximum \(\log2\).

## Insertion and the ordinary exponential moment

Inserting a prime increases \(S\) by at most \(\log3\). At a boundary the gain is at most \(\log2\). At an interior split it suffices to show \(M(u)M(v)/M(uv)\le3\). For \(u,v\le1/2\), the ratio \((1-uv)/((1-u)(1-v))\) is increasing and at most three. For \(u,v\ge1/2\) use \(uv\ge1/4\). For \(u\le1/2\le v\) the ratio is \(2(1-uv)/(1-u)\le2(1-u/2)/(1-u)\le3\).

Take \(t=3/5,\ \beta=21/50\). For all sufficiently large \(p\),
\[
 \mathbb E U_p^\beta M(U_p)^t\le\rho<1.
\]
The integrand is bounded continuous and its uniform-law integral is strictly below one. The exact verifier uses monotone right endpoints on 2048 equal intervals and rounds upward to a millionth by comparing integer fiftieth powers; the rigorous upper is \(2045053650/2048000000\). Choose fixed prime \(p_0\) after which the uniform expectation bound holds. Starting with occupied \(p\ge p_0\), the expectation of the product of charge exponentials through \(Z\ge p\) is \(\le C(\log Z/\log p)^\beta\). Induct backwards: the next prime \(Q>Z\) costs at most one, and otherwise induction at \(Q\) gives at most \(C(\log Z/\log p)^\beta\rho\). Choose \(C\ge1/(1-\rho)\). Adding an artificial occupied boundary anchor at \(p_0\) adds a nonnegative boundary charge, so
\[
 \mathbb E\exp(tS_{(p_0,Z]})\ll(\log(2Z))^\beta.                               \tag{4}
\]

## Recovering the unrestricted mass

For the finite prefix use \(\Delta=D/H\). First assume \(k\le K=8\lambda\), so (2) at fixed \(p_0\) gives \(S(n)\ge\lambda-o(\lambda)\) uniformly. For every \(n=ud\), insertion gives \(S(n)-S(u)\le\omega(d)\log3\). Since \(t\log3<\log2\), all eligible \(\phi(d)\) at a fixed \(u\) are divisible by a common \(2^{j(u)}\) with
\[
 2^{-j(u)}\ll L^{-t+o(1)} e^{tS(u)} .
\]
One may take \(j(u)=\max(0,\lceil(\lambda-o(\lambda)-S(u))/\log3\rceil-1)\) with the uniform lower bound from (2); at most one prime of \(d\) is even.

Choose \(1<E<E_0\). There is a divisor \(E\le d\le2bKE\). Indeed until the first prefix exceeding or meeting \(E\), each appended prime is at most \(2bK\) times the current product. Inductively the intervals \([d,2bKd]\) over divisors of that product cover the whole interval from one to \(2bK\) times the product: adjoining \(p\) puts a scaled second copy starting at \(p\), so the intervals overlap. The divisors of the crossing prefix thus have consecutive ratios at most \(2bK\), and its least divisor at least \(E\) is at most \(2bKE\). Select one deterministically.

For fixed \(u=n/d\) the eligible \(R_d\) lie in an interval of length \(O_x(h)\), and \(R_u,R_d\gg_x1\). In \(d\asymp W\) distinct squarefree labels have distinct ratios (largest uncancelled prime), and the common numerator divisor gives spacing \(\gg 2^{j(u)}/W^2\) by cross multiplication. The reciprocal weight across this dyad is \(O_x(W^{-1}+hW2^{-j(u)})\). Summing the dyads gives \(O_x(E^{-1}+hKE2^{-j(u)})\). The atom is \(V(Z)/\phi(n)\ll_xV(Z)/(ud)\), and \(V(Z)\sum_u e^{tS(u)}/u\le\mathbb E e^{tS}\) since \(1/u\le1/\phi(u)\); likewise without the exponential. Hence the class costs \(O(E^{-1}+hKE L^{-t+\beta+o(1)})\). Take \(E=H^{1/2}L^{(t-\beta)/2}\), absorbing \(K=L^{o(1)}\). The log saving is \((t-\beta)/2=9/100\) up to \(o(1)\).

For \(8\lambda<k\le K=6L/\lambda\), repeat the divisor estimate with \(j(u)=\max(0,\lceil8\lambda-\omega(u)-1\rceil)\). Then \(2^{-j(u)}\ll L^{-4\log 2}2^{\omega(u)/2}\), and \(V(Z)\sum_u2^{\omega(u)/2}/u\ll_A L^{\sqrt2-1}\) by the Euler product. The optimized bound is \(O(H^{-1/2}L^{-[4\log2-(\sqrt2-1)-1]/2+o(1)})\), stronger than claimed. Finally \(k>K\) has probability \(O(H^{-3})\) by \((e\mathbb E k/K)^K,\ \mathbb E k\le\lambda+O_A(1)\). For the full law truncate at \(H^3\); the expected omitted loss is \(O(H^{-3})\), so one may enlarge the window by \(h\) except on \(O(H^{-2})\), preserving a strict right hit.

First crossing below \(x\) from strictly above it at a prime \(p\) has probability at most \(p^{-1}\Pr(0<R_{<p}-x\le x/(p-1))\) and each such prefix atom is \(V(p)/\phi(n)\). Since \(1/V(p)\ll\log p\), the reciprocal sum for this \(p\) is \(O(p^{-3/2}(\log p)^{1-c})\). Summing over primes using partial summation proves the asserted tail.
