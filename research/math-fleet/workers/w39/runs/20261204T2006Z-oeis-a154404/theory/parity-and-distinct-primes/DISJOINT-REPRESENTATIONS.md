# Many representations simultaneously disjoint in all three summands

Let \(a(n)\) be the registered number of triples \(n=p+F_s+C_t\). Let \(\nu(n)\) be the maximum number of such triples one can select so that each selected odd prime is different, each selected Fibonacci index is different, and each selected Catalan index is different. Both sequences are strictly increasing on the registered indices, so the underlying summand values are distinct within each coordinate too.

Fix a residue \(r\bmod M\). Suppose at least one index \(s\) satisfies \((r-F_s,M)=1\). There are constants \(c,\eta>0\) depending only on this fixed progression such that every sufficiently large \([X/2,X]\) contains an \(\eta\) fraction of its progression members with
\[
             \nu(n)\ge c\frac{\log X}{\log\log X}.
\]
This includes the even integers, the odd integers, and the compressed 6,286-bit progression that excludes the first five Catalan indices. For either parity, or any such fixed progression, the mean of \(\nu(n)\) over this dyadic interval lies between constant multiples of
\[
 \frac{\log X}{\log\log X}
 \quad\text{and}\quad
 \frac{\log X\,\log\log\log X}{\log\log X},
\]
respectively. The logarithmic exponents therefore agree. These are written estimates concerning the original representation function. The universal lower bound \(a(n)>0\) for every \(n>4\) remains open.

## Collision bounds for the three coordinates

Put \(L=\log X\) and \(u=\log L\). For each \(n\), write \(d_s(n),e_t(n),f_p(n)\) for the numbers of registered triples at the indicated Fibonacci index, Catalan index, and prime. Every degree refers to actual indexed triples. The bounds below sum over positive \(n\le X\).

* At a Fibonacci index, \(d_s(n)\) counts representations of \(n-F_s\) by an odd prime plus a Catalan number. For the unrestricted two-term count \(r_C(v)\), one has \(\sum_{v\le X}r_C(v)^2\ll Xu\). There are \(O(L)\) available Catalan indices. The diagonal costs \(O(LX/\log X)=O(X)\). For two different indices the nonzero difference \(d=C_i-C_j\) has \(|d|\le X\). An odd difference gives no pair of odd primes. For each even difference the two-linear-form sieve bounds the pair count by \(O(Xw(d)/L^2)\), where \(w(d)=\prod_{q>2,\ q\mid d}(1+1/(q-2))\ll u\) uniformly. These are the same estimates used in the [two-term support proof](../prescribed-minimum/SPARSE-FIBONACCI-PREFIX.md), valid throughout \(|d|\le X\). For instance one can remove \(p\) or \(p+d\) of size at most \(X^{1/8}\), costing \(O(X^{1/8})\) per pair, before using the sieve. Summing over \(O(L^2)\) pairs and translating over all \(O(L)\) eligible Fibonacci indices gives
  \[
       \sum_{n\le X}\sum_s d_s(n)^2\ll XLu .
  \]
* At a Catalan index, \(e_t(n)\) counts a prime plus a Fibonacci number at \(n-C_t\). Lee's second moment gives \(\sum_{n\le X}\sum_t e_t(n)^2\ll XL\). [Lee, Lemma 3](https://arxiv.org/pdf/1011.0173)
* At an odd prime \(p\), the [kernel-verified multiplicity bound](https://github.com/tharunekam/math-work/actions/runs/47455448417) gives \(f_p(n)\le2\), since a fixed shift has at most two representations \(F_s+C_t\). Thus \(\sum_p f_p(n)^2\le2a(n)\). Summing \(\sum_{n\le X}a(n)\ll XL\) follows either from the mean or from \(O(L^2)\) shifts and \(\pi(X)\ll X/L\).

Denote the sum of the three squared-degree sums at \(n\) by \(D(n)\). We have \(\sum_{n\le X}D(n)\ll XLu\). This estimate remains an upper bound after restricting to any progression or dyadic interval.

## Selecting disjoint triples

The [positive-proportion theorem on a fixed progression](README.md) gives constants \(a,b>0\) such that at least \(bX\) target integers in the specified progression and interval have \(a(n)\ge aL\). Its fixed-modulus hypothesis is exactly that a Fibonacci residue makes \(r-F_s\) a unit. Choose a fixed sufficiently large \(A\). Markov's inequality deletes at most \(bX/2\) integers with \(D(n)>ALu\), leaving at least \(bX/2\).

For each remaining \(n\), form the finite graph whose vertices are all registered triples; an edge means the triples share at least one coordinate. Write \(V=a(n)\) and \(E\) for its number of edges. Count edges separately at each coordinate, allowing duplicate counts: \(V+2E\le D(n)\), since each coordinate's degrees sum to \(V\) and its ordered pairs of distinct incident triples sum to the squares minus \(V\). A uniform random ordering of the vertices selects the vertices earlier than all of their neighbors, which form an independent set. Its expected size is \(\sum_v1/(1+\deg v)\ge V^2/(V+2E)\) by Cauchy–Schwarz. Some independent set therefore has size at least \(a^2 L/(Au)\). This is a set of triples disjoint in all three coordinates. It proves the positive-proportion and mean lower bounds.

For the mean upper bound let \(B(X)\) count the distinct odd-prime-plus-Catalan integers through \(X\). Pointwise \(\nu(n)\) is no larger than the number of distinct usable Fibonacci indices. Thus
\(\sum_{n\le X}\nu(n)\le O(L)B(X)\ll XL\log u/u\) by the two-term support estimate. A fixed progression has \(\asymp_M X\) members in the dyadic interval, proving the stated upper bound. The argument places no lower bound on the minimum over an interval.
