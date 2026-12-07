# Sampling the edge for coherent residues

Assume every finite prefix of the residues has a common center. Let \(\beta\) be the limiting Haar measure of the finite cylinder unions. The following deductions use the uniform selected-cell bound in [the coherent power cutoff note, Eq. (1)](https://erdosproblems.ai/wiki/research/erdos_25/coherent_power_cutoff) and the global divisor-interval estimate in [Ford, Theorem 1(v)](https://annals.math.princeton.edu/2008/168-2/p01). They concern ordinary natural density and allow CRT lifts of arbitrary height.

* A fixed balanced divisor suffices: each large modulus has a divisor \(q^{\theta+o(1)}\) for one fixed \(0<\theta<1\).
* It also suffices that the accumulation values of \(\log P^+(q)/\log q\) form a Lebesgue-null subset of \([0,1]\).
* A third sufficient condition is that for some fixed \(K\ge1\) the \((K+1)\)-th largest prime factor, counted with multiplicity and padded by ones, is \(q^{o(1)}\).

Under any one of these assumptions the delayed union has natural density \(\beta\), with finite approximation from inside in upper natural density.

## Small witnesses and the edge

Fix \(0<\eta<1/2\) and a finite prefix \(F\). If an integer after the finite activation delays is missed by \(F\) and has an active witness \(q\le X^{1-\eta}\), its least full covering modulus is active too. The selected first-hit cells beyond \(F\) have total Haar measure at most \(\beta-\beta_F\). On \([1,X]\) the cited uniform cutoff bounds their relative count by \(f_\eta(\beta-\beta_F)\), where \(f_\eta(s)\to0\) as \(s\downarrow0\). Apply the finite theorem through modulus \(X\), whose cells agree with the infinite family's cells through that cutoff. It remains to bound the edge \(X^{1-\eta}<q\le X\).

For the balanced-divisor hypothesis, for any sufficiently small \(\eta\) and large \(X\) the divisor \(t\) lies between \(X^{(1-\eta)(\theta-\eta)}\) and \(X^{\theta+\eta}\). Choose a slightly smaller lower endpoint if needed to include an endpoint divisor. All such divisor cylinders share the original center. By Ford their total Haar measure is at most \(g(O_\theta(\eta))\), with \(g(u)\to0\), because shifting a finite union preserves Haar measure. Take the counting range to infinity at each fixed \(X\) in Ford's estimate. Every such \(t\) is at most \(X^{1-(1-\theta)/2}\) for small \(\eta\); the uniform cutoff applied to this entire finite divisor family then bounds the actual edge proportion by \(f_{(1-\theta)/2}(g(O_\theta(\eta)))\). Take \(X\) to infinity, enlarge \(F\), then send \(\eta\) to zero.

## Largest prime exponent in a null set

Fix a small \(a>0\). For moduli with \(P^+(q)\le q^a\), multiply prime factors until first crossing \(q^{1/2}\). The resulting divisor lies between \(q^{1/2}\) and \(q^{1/2+a}\). The preceding argument bounds the edge cost of these moduli by \(f_{1/4}(g(O(a+\eta)))\), for \(a,\eta\) sufficiently small. Constants here can be chosen uniformly for small \(a,\eta\).

For the other moduli put \(e(q)=\log P^+(q)/\log q\ge a\). Cover their compact set of possible limit points in \([a,1]\) by finitely many open intervals bounded away from zero, of arbitrarily small total \(\int dt/t\). Choose a smaller open cover with closure inside those intervals. Compactness puts all sufficiently large \(e(q)\ge a\) in the smaller cover, and scaling by \(\log q/\log X\in[1-\eta,1]\) puts them in the larger one for sufficiently small \(\eta\). For each prime \(p=P^+(q)\) coherence fixes one digit modulo \(p\). Every active hit through \(X\) has \(n\ge q\ge p\) and therefore the relative count for this digit is at most \(1/p\). Mertens' theorem on each fixed interval of normalized prime logarithms bounds the total by the chosen \(\int dt/t+o(1)\). Let this integral and \(a\) tend to zero after dealing with the finite head. This proof allows accumulation at zero and does not assume the limit-point set is finite.

## At most K prime factors of macroscopic size

Fix \(K\) in the third hypothesis. Write \(q=u v\), separating its top \(K\) prime factors (or all its prime factors when fewer than \(K\) exist). Every prime factor of \(v\) is \(q^{o(1)}\), uniformly along the family in the definition of the limit. Fix small \(b>0\). On the subfamily \(v\ge q^b\), multiplying prime factors of \(v\) until crossing \(q^{b/2}\) gives a divisor \(q^{b/2+o(1)}\), so the balanced-divisor argument applies. At fixed \(b\), its edge cost tends to zero as \(\eta\to0\).

If \(v<q^b\), delete from \(u\) all primes less than \(X^b\). The remaining factor \(d\mid q\) has at most \(K\) primes, all at least \(X^b\), and on the edge
\[
X^{(1-\eta)(1-b)-Kb}\le d\le X.
\]
For small \(b,\eta\) this excludes \(d=1\). Each \(d\) fixes one residue by coherence and its active hits have relative count at most \(1/d\). To bound the reciprocal sum, consider ordered prime tuples of each length \(1\le k\le K\) and write \(s_i=\log p_i/\log X\). The weighted empirical measures with weights \(1/p\) on \([b,1]\) converge by Mertens to \(ds/s\). Their finite products converge there as well; the fixed boundaries of the indicated shell have measure zero. Allowing repeated primes or order only enlarges the upper sum. At least one \(s_i\) is at least \(1/(2K)\). For fixed other coordinates, the width of its interval is at most \(\eta+(K+1)b\), so integration in this coordinate costs at most \(2K(\eta+(K+1)b)\); the other coordinates cost at most \((\log(1/b))^{k-1}\). The aggregate edge bound is \(O_K((\eta+(K+1)b)(1+\log(1/b))^{K-1})+o_{b,\eta,K}(1)\). It tends to zero by taking \(\eta\) to zero then \(b\) to zero. Finite unions of the subfamilies inherit internal approximation.

These deductions use coherence. Arbitrary residues modulo different multiples of a prime need not prescribe the same digit. The unrestricted Erdős 25 question remains open.