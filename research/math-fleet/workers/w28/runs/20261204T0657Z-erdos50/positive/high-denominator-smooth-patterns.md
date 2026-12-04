# High reduced denominators with no intermediate prime mark

**Paper-level result.** An independent review checked the extraction of disjoint prime configurations, the stage capacities, the uniform approximation on compact target intervals, the denominator bound and the probability estimate.

**Deterministic approximation.** Let \(K\) be a compact subinterval of \((0,1)\) and \(B>0\). For all sufficiently large \(T\) and every \(y\in K\), one can find a squarefree \(m\), all of whose prime factors are at most \(2T\), such that
\[
 0\le \varphi(m)/m-y\le T^{-B},\qquad
 \log\operatorname{den}(\varphi(m)/m)\ge T/(\log T)^{C_B}.
\]
Here the denominator is in lowest terms. The construction gives a deterministic obstruction to using high reduced denominator and exact recognizability to force a prime in a specified late range. It gives no lower bound of order the window width for the corresponding Euler probability.

Write \(w(s)=\log(s/(s-1))\) and \(t_y=-\log y\). Put \(R=\lceil B\rceil+1\), and choose \(0=\delta_0<\delta_1<\cdots<\delta_R=1/2\). Partition \((T,2T]\) into \(R\) disjoint intervals of comparable lengths; one interval supplies each order \(r=1,\ldots,R\). Each such interval contains \(\gg_R T/\log T\) primes by the prime number theorem.

**Prime configurations.** At order \(r\) construct many disjoint integer configurations
\[
 \left\{a+\sum_{i=1}^r e_i d_i:e_i\in\{0,1\}\right\}
\]
all of whose \(2^r\) elements are distinct primes in the designated interval. The first \(r-1\) shifts are positive and at most \((\log T)^{O_r(1)}\); the last shift in each configuration is between \(T^{\delta_r}/(\log T)^{O_r(1)}\) and \(T^{\delta_r}\).

Begin with singleton prime configurations. Given \(M\gg T/(\log T)^C\) disjoint translated copies of one short configuration, sort their initial positions and pair consecutive ones. The sum of these disjoint gaps is at most \(T\); at least \(\gg M\) pairs have gap at most \(O(T/M)\). Pigeonholing an integer gap supplies \(\gg M^2/T\) disjoint pairs with the *same* gap. Each pair is a translate of one new configuration with that extra shift. Repeat \(r-1\) times. The surviving initial positions have cardinality \(M\gg_r T/(\log T)^{O_r(1)}\). For the last shift, partition the interval into consecutive bins of length \(H=T^{\delta_r}\). Bins with fewer than \(cMH/T\) initial positions together contain fewer than \(M/2\) of them, for a suitable constant \(c>0\). In each remaining bin having \(n\) initial positions pair the first \(\lfloor n/4\rfloor\) with the last \(\lfloor n/4\rfloor\). The pairs of positions are at least \(n/2-O(1)\) apart because they are distinct integers. This gives \(\gg M\) disjoint configurations with the asserted final shift. Disjointness at each step also ensures that their internal subset sums produce no repeated primes.

Within each configuration, permit the selection of either all even-parity vertices or all odd-parity vertices. Exactly \(2^{r-1}\) primes are selected. The difference between the two sums of \(w(p)\) is, in absolute value, the mixed forward difference \(|\Delta_{d_1}\cdots\Delta_{d_r}w(a)|\). Since
\[
 w(s)=\int_0^1(s-u)^{-1}\,du,\qquad
 w^{(r)}(s)=(-1)^r r!\int_0^1(s-u)^{-r-1}\,du,
\]
the integral formula for the finite difference gives upper and lower bounds within fixed factors of \(T^{-r-1}\prod_i d_i\). Choose the smaller sum as the baseline. Switching to the larger increases the total by a quantity between
\[
 T^{-r-1+\delta_r}(\log T)^{-O_r(1)}
 \quad\text{and}\quad T^{-r-1+\delta_r}(\log T)^{O_r(1)}.
\]
The sum of all available increments at order \(r\) is at least \(T^{-r+\delta_r}(\log T)^{-O_r(1)}\).

**Filling the target.** The sum of all baselines is bounded by \(\sum_{T<p\le2T}w(p)\ll1/\log T\), uniformly small compared with \(t_y\). First use the primes \(p\le T/2\), selecting a prime greedily whenever its \(w(p)\) does not exceed the remaining target after baselines. This leaves a nonnegative residual \(O_K(1/T)\). Indeed consecutive sufficiently large prime weights have ratio at most \(3/2\) by the prime number theorem. There is a skipped prime beyond this fixed threshold and before a fixed larger bound, uniformly on the original compact target range, since the partial sums of the weights diverge. Immediately after a skip the residual is less than its weight. Subsequently a residual bounded by twice the last weight stays bounded by twice the current weight: on a selection the previous two-weight bound minus the current weight is at most twice the current weight. Apply this at the last prime below \(T/2\).

Proceed through orders \(r=1,\ldots,R\), greedily adding available increments that fit. At order \(r\) the capacity just found exceeds the residual from the preceding order for large \(T\), since \(\delta_r>\delta_{r-1}\). The new residual is bounded by the largest single increment, of order at most \(T^{-r-1+\delta_r}(\log T)^{O_r(1)}\). (If all increments are used the residual is zero; a skipped increment bounds every subsequent residual.) At the end this is less than \(T^{-B}\). Exponentiation from log coordinates cannot increase this absolute error.

The final order alone forces selection of \(\gg_R T/(\log T)^{O_R(1)}\) primes exceeding \(T\). For each such odd prime \(p\), no prime factor \(s\le2T\) of \(m\) can have \(p\mid s-1\): then \(s-1\) would be an even multiple of \(p\) at least \(2p>2T\), apart from the impossible case \(s=2\). Hence every one survives reduction of \(\varphi(m)/m\), proving the denominator lower bound.

**Application at a fixed rational centre.** Fix any nonattained rational \(x\in(0,1)\), a large \(P\), and any prime \(P<q\le 2P\). Put \(T=P^{2/5}\), \(y=x/(1-1/q)\), and use any \(B>5\). The resulting actual parent has all marks \(\le2P^{2/5}<\sqrt P\) and has reduced denominator exceeding every fixed power of \(P\). Adding \(q\) gives
\[
 0<\varphi(mq)/(mq)-x=o(P^{-2})
\]
uniformly in \(q\); strictness follows from nonattainment. Both ratios therefore pass exact recognition, and the two-prime sieve's earlier-mark condition cannot be deduced from denominator size or closeness, even here. This remains true on adding any fixed positive multiple of \(P^{-2}\) to the desired child target before approximating it.

These patterns require \(k\gg T/(\log T)^{O_B(1)}\) large selected primes. In the independent Euler law their entire class has probability smaller than every power of \(T^{-1}\): the unconditional expected number of selected primes in \((T,2T]\) is \(O(1/\log T)\), and the factorial-moment bound gives \(\Pr(N\ge k)\le (e\,\mathbb EN/k)^k\). The construction rules out a universal patternwise implication and leaves the weighted problem open. No claim of priority for the approximation construction is made.
