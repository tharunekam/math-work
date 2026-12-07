# A subexponential cofactor bound for arbitrary singleton residues

Write each distinct selected modulus \(q=dp\) using a designated prime factor \(p\). Suppose \(D=D(X)\to\infty\),
\[
(\log D)^4=o(\log X),\qquad
\sum_{\substack{q\in Q,\ q\le X\\d>D}}1/q=o(1).
\]
Then the delayed singleton union admits finite internal approximation in upper **natural** density and has natural density equal to its full Haar cylinder measure. This covers \(d\le\exp((\log q)^c)\) eventually for any fixed \(c<1/4\). The fourth power can be replaced by a third power if the number of distinct digits modulo \(p\) among its children \(dp\) is uniformly bounded, or the sum of \(1/d\) over all its children is uniformly bounded for each \(p\).

The analytic input is the [finite interval equidistribution estimate](https://erdosproblems.ai/wiki/research/erdos_25/quasipolynomial_equidistribution), an author-recorded research note based on the bounded-independence theorem for DNF Boolean formulas. It asserts that any union of congruences with moduli at most \(M\) differs from its full-period mean by at most \(C/M^2\) on any interval of at least \(E(M)=\exp(A(\log M)^3)\) consecutive integers, for absolute \(C,A\). The estimate permits any number of residues at a single modulus. We use it also for complements and differences of nested unions. At integer cutoff \(X\) put \(M=\max(3,\lceil D\rceil,\lceil\log X\rceil)\) and \(E=E(M)\). [SoftGuard.lean](SoftGuard.lean) verifies the finite exponential charging inequality, mark-product identity, and preservation of a uniform discrepancy under weighted averaging. The analytic input and the density conclusion are prose arguments.

## Prime digits and random marking

The \(p\le d\) subfamily with \(d\le D\) uses only moduli \(\le D^2\). On \([1,X]\) its full union outside any fixed head equidistributes by the same input with modulus bound at least \(D^2\) and at least the fixed head's largest modulus. The activation lag changes at most \(D^2=o(X)\) locations. The complementary large cofactors have normalized cost at most the reciprocal tail in the hypothesis. Increasing the fixed head exhausts the full Haar union. This proves internal approximation for this subfamily.

For \(p>d\), follow [the prime-coordinate proof](NaturalPrimeCofactor.md). Write \(C_{p,d}=[a_{dp}]_d,\ b_{p,d}=a_{dp}\bmod p\). Let \(F_{p,d}\) be \(C_{p,d}\) minus all earlier parent classes with the same \(p,b_{p,d}\), ordered by increasing \(d\). If a child is active, the first matching parent for the same prime digit has an active child as well. The conditional probability of any hit upon revealing the \(p\)-adic coordinate is \(f_p=\sum_d 1_{F_{p,d}}/p\), because each qualifying digit occurs once. On the final Haar survivors \(\sum_p f_p<\infty\) almost everywhere, by [first-hit accounting](HazardAccounting.md). See also [the prior prime filtration note](https://erdosproblems.ai/wiki/research/erdos_25/prime_filtration).

Fix \(h>0\) and an old prime head \(p\le J\), with full union \(U_J\) and delayed union \(B_J\). The head is finite since \(d<p\). At a cofactor level \(t\) put
\[
V_{p,b,t}=\bigcup_{d\le t,\,b_{p,d}=b} C_{p,d},\qquad
S_{J,t}=\sum_{p>J,b}1_{V_{p,b,t}}/p
       =\sum_{d\le t,p>J} 1_{F_{p,d}}/p .
\]
Independently mark each pair \((p,b)\), \(p>J\), with probability \(1-\exp(-1/(ph))\). Let \(R_t\) be the union of all its marked \(V_{p,b,t}\). For a fixed point \(z\) its probability of avoiding \(R_t\) is \(\exp(-S_{J,t}(z)/h)\); this follows from the finite product and monotone limits, including \(S=\infty\). Each realization of \(R_t\) uses finitely many distinct congruence classes, all of moduli at most \(t\), even though the set of labels is countable.

## Counting activated hits

Discard \(d>D\) at the assumed cost. On the complement of the old head, the indicator of \(S_{J,D}>h\) is bounded by \((1-e^{-1})^{-1}(1-e^{-S_{J,D}/h})\). To compare the arithmetic and Haar means of the expression times \(1_{G\setminus U_J}\), average the uniform discrepancy bound for \(1_{R_D\cup U_J}-1_{U_J}\). For \(X\) large the old fixed moduli are at most \(M\) and \(X\ge E\). This bounds the relative count of this case by
\[
(1-e^{-1})^{-1}\int_{G\setminus U_J}(1-e^{-\sum_{p>J}f_p/h})\,d\mu+o_X(1).
\]
At fixed \(h\) the integral tends to zero as \(J\to\infty\). On the final survivors this follows by dominated convergence; on \(U\setminus U_J\) it follows from exhaustion by finite heads. Full and delayed heads differ only finitely.

For a remaining hit with \(S_{J,D}\le h\), its first matching parent \(d\le D\) obeys \(1_{F_{p,d}}e^{-S_{J,d}/h}\ge e^{-1}\). Along the child progression \(n=a+dp k,\ 0\le a<dp,\ k\ge1\), the conditional mean of this weight is
\[
\rho_{p,d}=d\int 1_{F_{p,d}}e^{-S_{J,d}/h}\,d\mu .
\]
Indeed own-parent membership is automatic, and avoiding the earlier same-digit parents together with avoiding the random marked union is avoiding a single union of congruences of moduli at most \(d\). Pulling a parent congruence modulo \(e\) back to \(k\) gives either the empty set or one congruence of modulus \(e/\gcd(e,dp)\le d\). Because \(p>d\) and \(d\mid L_d=\operatorname{lcm}(1,\ldots,d)\), \(\gcd(dp,L_d)=d\), and the quotient samples the entire parent coset for those conditions. If \(p\le X/(2dE)\), the interval \(1\le k\le\lfloor(X-a)/(dp)\rfloor\) has at least \(E\) terms for large \(X\). Its contribution divided by \(X\) is at most \((\rho_{p,d}+O(M^{-2}))/(dp)\). The total discrepancy is \(O(M^{-2}(1+\log D)\sum_{p\le X}1/p)=o(1)\).

The sum of the coefficients \(\rho_{p,d}/(dp)\) is at most \(h\). Pointwise, a finite increment \(\Delta S_d\) of the increasing cumulative hazard at \(d\) has charge \(\Delta S_d e^{-S_{J,d}/h}\), bounded by \(\int_{S_{J,d-1}}^{S_{J,d}} e^{-u/h}\,du\). The total charge is at most \(h\). At an infinite increment or afterwards each individual mark term with exponent \(e^{-\infty}\) vanishes; summing individual nonnegative terms before integration avoids an undefined product. Thus all these low-weight hits cost at most \(eh+o(1)\).

For the short quotient intervals, \(p>X/(2dE)\), charge the full active progression by \(1/(dp)\). The lower prime endpoint has logarithm at least \((\log X)/2\) for large \(X\). Chebyshev and partial summation give
\[
\sum_{X/(2dE)<p\le X}1/p\ll (1+\log d+\log E)/\log X.
\]
Summing over \(d\le D\) costs \(O(((1+\log D)^2+(1+\log D)(\log M)^3)/\log X)=o(1)\). We have taken \(X\to\infty\) at fixed \(h,J\). Now let \(J\to\infty\), then \(h\downarrow0\). A finite prime head lies inside a finite numerical head. The two subfamilies combine by finite subadditivity.

If each prime has at most \(B\) digits among its children, all the omitted short intervals are contained in at most \(B\) active classes per prime \(p>X/(2DE)\); each starts after \(p\). The resulting cost is \(O_B((1+\log D+\log E)/\log X)=o(1)\) when \((\log D)^3=o(\log X)\). The same conclusion follows by charging \(1/(dp)\) when \(\sum_d1/d\le B\) uniformly at each prime.

## Checking the boundary of the counting argument

Let \(s=(\log X)^{1/4},D=\lfloor e^s\rfloor,H=\exp(As^3)\), and include all \(q=dp\) with \(d\le D,\ X/(2dH)<p\le X/(4d)\). They are distinct because \(p>D\) is their largest prime. All activate before \(X/2\). Their reciprocal sum is bounded below by a positive constant independent of \(X\): for each \(d\) sum the primes over order \(\log H\) dyadic intervals, each contributing \(\gg1/\log X\) by the prime number theorem uniformly at these heights, and then sum \(1/d\). Give each modulus an independent uniform residue. At every \(n\in[X/2,X]\) its deletion probability is \(1-\prod_q(1-1/q)\), bounded below. A deterministic assignment therefore deletes a positive fraction of this interval. The same expression is the expected Haar footprint. This finite construction shows why an estimate simply discarding all short intervals cannot improve the fourth-power endpoint for arbitrary digits. It supplies no infinite counterexample.

A possible counterexample to the unrestricted problem must evade these controlled cofactor regimes. Neither this criterion nor the finite boundary example settles the general question.
