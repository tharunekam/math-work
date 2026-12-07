# Independent review of the exceptional-set gauge

I checked the proof for \(E=\{x\in(0,1):0<F'(x)<\infty\}\), with existence of the two-sided derivative understood. It gives a countable cover by sets \(E_n\) with
\[
 N(E_n,h)\ll_n h^{-1}\frac{\log\log\log(1/h)}{\log(1/h)} .
\]
The count concerns the centres themselves. It does not estimate the dimension of a carrier for the Euler-product probability law.

**Arithmetic input.** The prime jump lower bound \(J_Z^+(x)\ge1/n\) puts at least \(1/(nZ)\) of the *unconditional* law of the prefix through primes \(<Z\) in \([x-2/Z,x+2/Z]\). The separation inequality for all squarefree prefixes shows any such path must reach \(W=\sqrt Z\). Before reaching \(W\), the separation is \(>4/Z\), while monotonicity keeps each prefix above \(x-2/Z\). Subtracting the final error gives the positive gap in (4). For \(K=\lceil8\log\log Z\rceil\) the excluded probability is \(O((\log Z)^{1-8\log 2})=O((\log Z)^{-2})\). The condition \(\omega(m)\le K\) is used only for the pathwise implication to the two gates.

**Distribution of the maximal component.** In the independent geometric valuation model the cylinder associated to a \(t\)-dense integer \(a\) fixes every valuation at primes \(p\le ta\). Its probability is \(M(ta)/a\). Every prime factor of \(a\) lies in that range, and a later active prime is \(>ta\), so the cylinders are disjoint and describe the finite maximal initial \(t\)-dense product. Weingartner's Lemma 6 gives total mass one for every real \(t\ge2\), excluding an infinite component. In the dyadic range \(2^jV\le a<2^{j+1}V\), uniform Saias counting and Mertens give mass at most \(C\log t/(\log(2^j V))^2\) for \(V\ge t\ge2\). Summing in \(j\) gives \(C'\log t/\log V\) with absolute constants. The squarefree bits can be realized as positivity indicators of these independent valuations. [Weingartner, definition of \(D\), equation (2), and Lemma 6](https://arxiv.org/pdf/1405.2585)

**Conditioning at the stopping prime.** Reveal the squarefree bits in increasing prime order and let \(P_0\) be the first prime at which their product \(q_0\) reaches \(W_0=\log Z\). The first gate requires the prefix to be \(t_0\)-dense and \(q_0\le W_0^3\). It is measurable from the history through \(P_0\), including the zero bits. On each fixed successful history the future bits retain their product law. A necessary continuation event depends only on those bits and \(q_0\): their squarefree product must reach \(W/q_0\), with each added prime at most \(t'=t_1q_0\) times its previous tail product. Extend the future bits to geometric valuations and add fresh independent valuations at primes \(\le P_0\). Every added active small prime is \(\le P_0\le q_0\le t'\), so none can stop the new component. Increasing exponents and inserting these small factors can only make future dense-divisor tests easier. After the coupling, the full geometric law has parameter \(t'\) fixed at the value for this history, and its target \(W/q_0\) exceeds \(t'\) uniformly for large \(Z\). Thus its uniform bound applies separately at each successful history. No claim of independence between the two success gates is needed. In particular one must not condition the future bits on the eventual near-centre event or on the final count cutoff.

The two bounds multiply to
\[
 O_n\!\left(\frac{\log\log\log Z}{\log\log Z}\right)
 O_n\!\left(\frac{\log\log Z}{\log Z}\right).
\]
The packing step charges disjoint radius-\(2/Z\) intervals against this one global prefix probability. A maximal \(5/Z\)-separated set supplies a radius-\(5/Z\) cover. Choosing a prime \(10/h\le Z\le 21/h\) transfers the estimate to every sufficiently small \(h\).

**Gauge direction.** For \(g(h)=h\log(1/h)/\log\log\log(1/h)\), each \(E_n\) has covers at all small scales of bounded \(g\)-cost. The \(E_n\) can be taken Borel since \(F\) is continuous, its derivative conditions are Borel, and the finite-prefix jump inequalities are Borel. Hence \(E\) has sigma-finite \(\mathcal H^g\). If \(f/g\to0\), each fixed class has arbitrarily small \(f\)-cost and the countable union is \(\mathcal H^f\)-null. The proof gives no endpoint nullity at \(f=g\), no finite bound for \(\mathcal H^g(E)\) over the whole union, and no upper dimension strictly below one.

