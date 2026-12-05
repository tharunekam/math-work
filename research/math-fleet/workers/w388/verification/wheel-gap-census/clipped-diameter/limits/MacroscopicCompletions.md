# Sparse old observations and unrestricted later congruences

Fix \(0<\alpha,c<1\), \(x=\lfloor\alpha z\rfloor\), and a constant \(K\). Let \(D\) be prescribed old survivors, with
\[
                    |D|\le K\log z/\log\log z ,
\]
and let \(T\) be a disjoint set of at most \(c\pi(x)\) prescribed old covered sites. Assume \(D\) omits a residue at every prime through \(x\), and the diameter of \(T\cup D\) is at most a fixed power of \(z\). For any fixed \(A\), choose any menu of at most \(z^A\) integer interval origins. The menu may depend on \(z\) and the observed sites. Its coordinates need not be close to those observations.

There is a constant \(C=C(\alpha,c)\) such that at all sufficiently large \(z\) there is **one** assignment of all old rows through \(x\) consistent with \(D,T\) for which no subsequent assignment of the primes \(x<q\le z\) covers any of the stated intervals of length \(\lceil Cz\rceil\). Each later prime is allowed to cover every site in its selected congruence class. The conclusion also holds for a menu of directed arms, since each length-\(\lceil Cz\rceil\) test is a fixed interval.

## Locating one dense partial sieve

Fix \(0<\beta<(1-c)\alpha\). At primes through \(\beta z\) choose independent uniform forbidden classes. The event \(E\) that \(D\) survives has probability at least \(z^{-K+o(1)}\), uniformly. The product of reciprocal costs at primes up to \(2|D|\) is bounded using \(\sum_{p\le2|D|}\log p=O(|D|)\), and the cost at the other primes follows by expanding \(-\log(1-|D|/p)\). The entire set \(D\) is feasible by hypothesis.

The Chinese remainder theorem identifies these random rows with a uniform shift of the primorial's reduced residues. In any fixed interval of length \(H=\lceil Cz\rceil\) the old-prefix survivor count \(X\) has mean
\[
      \mu=H\prod_{p\le\beta z}(1-1/p)
                   =(e^{-\gamma}C+o(1))z/\log z .
\]
For each fixed positive integer \(d\), Montgomery and Vaughan's even-moment theorem gives \(\mathbb E(X-\mu)^{2d}\ll_d \mu+\mu^d\), uniformly in the origin. Consequently, for every fixed \(\eta>0\), the probability that some one of the at most \(z^A\) intervals has fewer than \((1-\eta)\mu\) survivors, conditional on \(E\), is at most \(z^{K+A-d+o(1)}\). Choose \(d>K+A+1\). One compatible prefix is dense in every test interval at once. The same calculation gives conditional probability tending to one. [Montgomery and Vaughan, *On the distribution of reduced residues*, Annals of Mathematics (1986)](https://doi.org/10.2307/1971274) · [Bloom and Kuperberg, §1.1, explicit even-moment bound](https://www.research-collection.ethz.ch/server/api/core/bitstreams/96911a52-6551-47df-a9e3-8ae065a7412b/content)

Use primes \(\beta z<q\le x\) to cover \(T\) while continuing to spare \(D\). A given \(t\in T\) disallows only primes dividing the positive product \(\prod_{d\in D}|t-d|\). Each such site excludes \(O(|D|)\) primes in this band because the distances are polynomial in \(z\). The band has \((\alpha-\beta+o(1))z/\log z>c\pi(x)+\Omega_{\alpha,c,\beta}(z/\log z)\) primes. Thus distinct usable primes can be assigned to all the tests. Each remaining old prime can avoid \(D\). All these chosen classes belong to the band whose capacity is bounded next, so their intersection with the dense windows needs no separate probabilistic estimate.

## More covered observations

The same conclusion holds for a much longer list of covered tests. Fix \(0<\beta<\alpha\). For some \(\kappa=\kappa(\alpha,\beta,A,K)>0\) it suffices to assume
\[
                          |T|\le\kappa z/\log\log z .
\]
Keep the polynomial diameter assumption and \(D\cap T=\varnothing\). Condition throughout on \(E\), under which the early classes remain independent and uniform among the residues sparing \(D\). For \(t\in T\), write \(M_t=\prod_{d\in D}|t-d|\), with empty product one. At \(p\nmid M_t\), the residue of \(t\) is available, so its conditional probability of escaping is at most \(1-1/p\). At \(p\mid M_t\) use one as an upper bound. Consequently
\[
  \Pr(t\text{ survives}\mid E)
       \le \prod_{p\le\beta z}(1-1/p)
              \prod_{p\mid M_t}(1-1/p)^{-1}
       \ll_{A,K}\frac{\log\log z}{\log z}.
\]
Indeed \(\log M_t=O_{A,K}((\log z)^2)\). The product over its prime divisors is largest up to constants when its logarithmic budget is spent on consecutive small primes. The prime number theorem and Mertens give \(M/\varphi(M)\ll\log\log(3M)\). For \(D=\varnothing\), the second product is one and no loss of \(\log\log z\) is needed.

The expected number of outstanding tests is at most \(O_{A,K}(\kappa)z/\log z\) in the same conditional law used for dense windows. For sufficiently small fixed \(\kappa\), Markov gives probability at least \(1/2\) of having at most \((\alpha-\beta)z/(2\log z)\) outstanding tests. Conditional probability \(1-o(1)\) already suffices for simultaneous density in every menu interval. Intersect the two events, and assign distinct eligible old reserve primes only to the outstanding tests. This proves the stronger statement. Brunel gave the protected-site miss bound and a density-sensitive improvement on its average. The simultaneous exclusion of every unrestricted macro-window completion here also uses the reduced-residue moments and the rank capacity bound. [Brunel, density-sensitive protected tests](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L10633-L10683)

## Counting everything the later rows can hit

Given any test interval, suppose an arbitrary row at \(q>\beta z\) is selected. Sites in it have the form \(b+qj\), with \(j\) in an interval of at most \(H/q+1\) integer positions. Among the original dense-prefix survivors these indices form an admissible set. They miss one class at each \(p\le\beta z\) since \(q\) is invertible modulo \(p\). Their cardinality is at most \(C/\beta+2\), so for sufficiently large \(z\) every prime exceeding \(\beta z\) misses a class automatically. Integer translations of the indices preserve admissibility.

The standard estimate \(H(k)\ge(\tfrac12-o(1))k\log k\) for minimum admissible tuple diameter implies that any interval of \(h\) positions contains at most \((2+o(1))h/\log h\) members of an admissible set. For large fixed \(C\) this bound applies uniformly across \(q\in(\beta z,z]\) with denominator at least \((1-o_C(1))\log C\). Hence **all** the rows in \((\beta z,z]\), including the witnesses used at the old primes, have total possible capacity at most
\[
  \frac{2+o_C(1)}{\log C}
     \big(C\log(1/\beta)+1-\beta+o_z(1)\big)\,\frac{z}{\log z}.
\]
We used PNT to obtain \(\sum_{\beta z<q\le z}1/q=(\log(1/\beta)+o(1))/\log z\). For fixed \(\beta\), take \(C\) sufficiently large that the displayed coefficient is strictly below \((1-\eta)e^{-\gamma}C\). The union of the selected rows cannot contain all the original dense-prefix survivors in any test interval. The same proof gives the conclusion regardless of how the prime classes above \(\beta z\) are chosen.

More precisely define
\[
 \Psi_\beta(C)=1-\beta+
    \sum_{k\ge2}\big(\min(1,C/H(k))-\beta\big)_+ .
\]
The sum is finite. A \(q\)-row in an interval of length \(\lceil Cz\rceil\) can contain \(k\) distinct prefix survivors only when \(q H(k)\le \lceil Cz\rceil-1\). Summing these rank conditions over the prime band gives the capacity upper bound \((\Psi_\beta(C)+o(1))z/\log z\). Thus any fixed \(C\) with \(\Psi_\beta(C)<e^{-\gamma}C\) works. For instance, for \(\beta=1/4,\ C=41/10\), only the known diameters \(2,6,8,12,16\) occur beyond the first site. The sum is \(367/160=2.29375 < (14/25)(41/10) < e^{-\gamma} C\). This allows \(x=\lfloor z/2\rfloor\) and any fixed \(c<1/2\), for example. Brunel already used this rank-capacity summation and the unconditioned macroscopic-prefix argument. The additional feature proved here is simultaneous preservation of many prescribed old outcomes, uniformly over a polynomial menu. [Brunel, anchored capacities](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1810-L1850) · [Brunel, typical origins and moment tail](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1969-L2016)

In particular, consider a positive certificate consisting solely of old site outcomes that guarantees all compatible old assignments can extend to a specified window of superlinear length, or to one among polynomially many such windows. If the certificate reports only \(O(\log z/\log\log z)\) surviving sites in the stated coordinate range, it must report at least \((1-o(1))\pi(x)\) covered sites. For any fixed \(c<1\) the theorem constructs a counterexample to a certificate reporting no more than \(c\pi(x)\) covered sites, since every proposed superlinear window contains the corresponding length-\(\lceil Cz\rceil\) test. Actual maximizing assignments need only exist, so this conclusion concerns universal inference from partial observations. In fact the strengthened conclusion forces \(\Omega_{\alpha,A,K}(z/\log\log z)\) covered observations. When no survivor is prescribed, it forces \(\Omega_\alpha(z)\) covered observations in the same polynomial-menu model. It supplies neither an upper bound for \(Y(z)\) nor a matching growth rate. The moment argument, reserve selection, and simultaneous capacity bound received independent mathematical review.
