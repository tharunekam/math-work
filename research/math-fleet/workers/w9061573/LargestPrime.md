# A largest-prime criterion for delayed singleton congruences

**7 December 2026.** Let \(Q\) be any set of distinct positive integers greater than one, each assigned one arbitrary residue \(a_q\pmod q\). Write \(p=P^+(q)\) for the largest prime divisor and \(d=q/p\) for its cofactor. Delete \(n\ge q\) if \(n\equiv a_q\pmod q\). We use \(H_X=\sum_{1\le n\le X}1/n\) and Haar probability \(\mu\) on \(G=\widehat{\mathbb Z}=\prod_p\mathbb Z_p\).

**Theorem.** Suppose there exists an integer cutoff \(D=D(X)\to\infty\), \(D=o(\log X)\), satisfying

$$\sum_{q\le X,\ q\in Q,\ d>D}\frac1q=o(1),\qquad
  \sum_{q\le X,\ q\in Q,\ d\le D,\ d<p}\frac1p=o(\log X).\tag{1}$$

Then finite unions of the delayed progressions approximate their full union \(B\) from within in upper logarithmic density. Thus the survivors have logarithmic density \(1-\mu(U)\), where \(U\) is the union of the full congruence cylinders. No condition on residues, multiplicity of a prime, or prime rank is needed beyond (1).

In particular it is sufficient that \(M(X)=\sum_{q\in Q,\ q\le X}1/P^+(q)=o(\log X)\). Take \(D=\lceil\sqrt{(1+M(X))\log(3X)}\rceil\); the first sum in (1) is at most \(M(X)/D\) and the second is at most \(M(X)\). A system of distinct prime representatives \(t_q\mid q\) gives \(M(X)\le\sum_{p\le X}1/p=O(\log\log(3X))\), as does bounded reuse with the corresponding constant. Alternatively the second condition in (1) follows whenever \(D\log\log(3X)=o(\log X)\), because at most one modulus is possible for each pair \((d,p)\).

**Proof.** Write \(L_t=\mathrm{lcm}(1,\ldots,t)\); Chebyshev gives \(\log L_t=O(t)\). For a periodic indicator of mean \(\rho\) and period \(L\), its harmonic mass through \(X\) equals \(\rho H_X+O(H_L)\) with absolute constant one. Bound the first \(L\) terms by \(H_L\), then bound each following (possibly partial) block after \(jL\) by \(\rho L/(jL)\). Apply this bound also to the complement. An original delayed progression has harmonic mass at most \(H_X/q\), by writing \(n=a_q+qk\) with \(0\le a_q<q\), \(k\ge1\).

The family with \(p\le d\) already has the conclusion. Its large-cofactor part \(d>D\) contributes \(o(H_X)\) by (1). All its other moduli divide \(L_D^2\), since \(p,d\le D\). For any fixed finite head \(E\), the full near union outside the full head has period dividing \(L_D^2 L_E\) with \(L_E\) fixed. Its Haar measure is at most the full family measure outside that head. The moving-period estimate therefore bounds its upper logarithmic density by this measure, with normalized error \(O((D+\log L_E+1)/H_X)=o(1)\). A finite head's delayed and full traces differ only finitely. Increasing the head gives finite approximation. We may now restrict to \(d<p\), and at the end unite the two approximable families.

Write \(C_{p,d}=[a_{dp}]_d\) and \(b_{p,d}=a_{dp}\bmod p\). For each fixed prime and digit give ownership to its first matching parent:

$$F_{p,d}=C_{p,d}\setminus\!\!\bigcup_{s<d:\,(p,s)\text{ present},\ b_{p,s}=b_{p,d}} C_{p,s}.$$

For each digit these sets are disjoint. If any matching child at a positive integer is active, the owning child is active since its modulus is smaller. Each prime stage has finitely many children because \(d<p\). Before exposing the \(p\)-coordinate of a Haar point in increasing prime order, the sets \(F_{p,d}\) are known from earlier coordinates. The conditional probability of a hit at stage \(p\) is therefore exactly

$$f_p(z)=\sum_d \mathbf1_{F_{p,d}}(z)/p\ \in[0,1].$$

On points avoiding all children, \(\sum_p f_p(z)<\infty\) almost surely. Indeed, the expectation of the indicator of no hits through the first \(N\) primes times \(\exp(\sum_{j\le N} f_{p_j})\) is at most one. This follows by conditioning successively, since \((1-f)e^f\le1\). Apply Fatou's lemma to the event of no hits and an infinite sum. This argument permits \(f_p=1\).

Fix a prime cutoff \(J\). Its retained head \(p\le J\) is finite; denote its full union by \(U_J\) and its delayed union by \(B_J\). For each cofactor put

$$ w_{J,d}(z)=\sum_{p>J}\mathbf1_{F_{p,d}}(z)/p,
\quad S_{J,t}=\sum_{d\le t}w_{J,d},\quad S_J=\sum_{p>J} f_p .$$

Nonexistent pairs contribute zero. The function \(w_{J,d}\) depends only on the residue modulo \(L_d\), even if its value can be infinite. Nonnegative summation gives \(S_{J,t}\uparrow S_J\) in \(t\). For every \(h>0\),

$$\mu(\{S_J>h\}\setminus U_J)\longrightarrow0\qquad (J\to\infty).\tag{2}$$

Indeed these sets decrease, and a point remaining in their intersection outside a Haar-null set would be a full survivor whose series of conditional hit probabilities has tails bounded below by \(h\).

At integer cutoff \(X\), discard all possible witnesses with \(d>D\) at normalized cost at most the first sum in (1). For \(d\le D\), the high-weight event \(S_{J,D}>h\), outside the old head, has period dividing \(L_D L_{U_J}\), where \(L_{U_J}\) is fixed for this \(J\). Its normalized harmonic mass is at most \(\mu(\{S_J>h\}\setminus U_J)+o_{X\to\infty}(1)\) by the moving-period estimate. Replacing the full head by its delayed version costs \(o(1)\) as well.

A remaining hit with low weight has an owning child \((p,d)\) with \(p>J\), \(d\le D\), and satisfies \(F_{p,d}\cap\{S_{J,d}\le h\}\). In its progression \(n=a_{dp}+dp k\), \(k\ge1\), this indicator has period dividing \(L_d\) and mean

$$\rho_{p,d}=d\,\mu(F_{p,d}\cap\{S_{J,d}\le h\}).$$

In fact \(d\mid L_d\), the indicator is supported on the parent residue modulo \(d\), and \(p>d\) is coprime to \(L_d\), so the quotient variable uniformly samples that whole parent residue class. Its harmonic mass through \(X\) is at most \((\rho_{p,d}H_X+H_{L_d})/(dp)\). The sum of the errors over \(dp\le X\), \(d\le D\) is \(O(\sum 1/p)=o(H_X)\) by (1). The main terms are controlled pointwise after integration:

$$\sum_{p>J,d}\rho_{p,d}/(dp)
=\int_G \sum_{d\ge1}\sum_{p>J}
\frac{\mathbf1_{F_{p,d}}(z)\mathbf1_{\{S_{J,d}\le h\}}(z)}p\,d\mu(z)\le h.$$

This is the sum of the nonnegative increments up to but excluding the first crossing of \(h\). It is at most \(h\) whether a crossing occurs or not. The indicated termwise form also handles infinite increments without any undefined product. Combining the bounds and taking \(X\to\infty\),

$$\overline{\operatorname{ld}}(B\setminus B_J)\le h+\mu(\{S_J>h\}\setminus U_J).$$

Take \(J\to\infty\) using (2), then \(h\downarrow0\). Every finite prime head is contained in a finite initial segment of the original numerically ordered moduli. Continuity of Haar measure along the finite unions gives the asserted limiting value. ∎

**Scope.** The conclusion holds for arbitrary singleton residues under the stated cofactor estimates. They can fail for sets containing many moduli in a large range, so this is a partial result on the unrestricted Erdős question. Ordinary density was not used in the moving-period argument and is not asserted by the theorem. A specific family with positive ordinary survivor density is worked out in [the prime-refinement example](PrimeRefinements.md).

**References.** [Erdős problem 25](https://www.erdosproblems.com/25); [research survey of known special cases and obstructions](https://erdosproblems.ai/wiki/research/erdos_25); [Chebyshev and Mertens estimates](https://wiki.math.ntnu.no/_media/ma3150/2019v/chebyshev_mertens.pdf). For the earlier first-hit quotient approach see [Chojecki, *Truncated Congruence Sieves and Erdős Problem 25*](https://www.ulam.ai/research/erdos25.pdf). This proof is an independent deduction; historical priority has not been established.

The prior [prime filtration note, equations (1)–(2)](https://erdosproblems.ai/wiki/research/erdos_25/prime_filtration) gives the prime-coordinate conditional hit probabilities and a survivor entropy bound. The ownership convention, stopped cofactor sum and transfer to activated integer counts here use that same conditional-probability viewpoint.
