# Many distinct prime witnesses in every progression with few odd prime divisors

Fix a positive modulus and a residue class. Refine to one permitted target parity by adjoining 2 to the modulus if needed. Let \(M,R\) denote the refined modulus and residue. For odd targets assume \(M\) has at most 17 distinct odd prime divisors. For even targets assume at most 25. There exist constants \(\eta_M,c_M>0\) such that for every sufficiently large \(X\), at least the fraction \(\eta_M\) of all integers
\[
 X/2\le n\le X,\qquad n\equiv R\bmod M
\]
have at least \(c_M\log\log X\) **different odd primes** \(p\) in registered representations \(n=p+F_s+C_t\). Constants can depend on the class, and can be made uniform in \(R\) for each fixed \(M\) by taking a finite minimum. This is a written result for the original representation function. The density statement leaves individual exceptions possible.

For an original odd modulus with at most 25 odd prime divisors, the even refinement alone gives a positive fraction of the unsplit class. Both refinements satisfy the result when there are at most 17 odd prime divisors.

## A common Fibonacci residue and sufficiently many Catalan indices

The [weighted index certificate](README.md) gives an index \(s_0\) of value parity opposite to \(R\), with at most two odd primes of \(M\) dividing \(R-F_{s_0}\). Indeed the weighted average of the potential number of distinct prime hits is strictly below three for any assignment of residues. Extend \(s_0\) to a positive index in the same Fibonacci period if needed. For this fixed \(s_0\), there are \(\gg_M\log Y\) distinct positive indices \(t\le Y\) such that \(\gcd(R-F_{s_0}-C_t,M)=1\).

With two odd hits use the two-coordinate construction. Its return times are syndetic in logarithmic scale and produce disjoint multiplicative windows up to \(Y\), each furnishing one suitable even Catalan index. With one hit the singleton construction gives \(t=a p^k\) for \(k\) in a fixed arithmetic progression. With no hits use an auxiliary odd prime outside the modulus in the singleton construction to obtain zeros at every prime dividing \(M\). In all cases \(C_t\) vanishes at the exterior primes including 2 and is a unit at each hit. These give precisely the stated logarithmic lower bound. [Two-odd-coordinate argument](../TWO-ODD-COORDINATES.md) · [Singleton construction](../SINGLE-COORDINATE.md)

## Counting actual distinct odd primes

Set \(Y=\lfloor\log X/(4\log 4)\rfloor\) and choose \(J\gg_M\log\log X\) such indices \(t\le Y\). Since \(C_t\le4^t\), their values are at most \(X^{1/4}\). Let \(P\) be any full Fibonacci period modulo \(M\). Use the \(\gg_M\log X\) indices \(s\equiv s_0\bmod P\) with \(X^{1/2}\le F_s\le X^{3/4}\). All chosen shifts \(F_s+C_t\) are distinct. Within one Fibonacci index the Catalans increase strictly, and the neighboring Fibonacci gaps in this range exceed \(X^{1/4}\).

For each selected pair, take primes in \([3X/5,7X/10]\) congruent to \(R-F_s-C_t\bmod M\). This class is a unit. The prime number theorem for a fixed arithmetic progression supplies \(\gg_M X/\log X\) odd primes, uniformly across the finitely many classes. Adding the shift gives \(n\) in the required dyadic interval once \(X\) is large. Let \(Z(n)\) count these witnesses. Distinct shifts produce distinct primes for fixed \(n\). Hence \(\sum Z(n)\gg_M XJ\) on this progression.

Let \(h(v)\) count prime-plus-Fibonacci witnesses for \(v\), extended by zero to nonpositive arguments. Lee's second-moment estimate gives \(\sum_{v\le X}h(v)^2\ll X\). By Cauchy–Schwarz,
\[
 \sum_{n\le X} Z(n)^2
 \le J\sum_t\sum_{n\le X} h(n-C_t)^2
 \ll XJ^2 .
\]
Here the left-hand sum can be taken over the indicated progression and interval, with \(Z=0\) elsewhere. Normalizing by its \(\asymp_M X\) members and applying the second-moment inequality at half the mean shows a fixed positive fraction have \(\gg_M J\) distinct primes, proving the assertion. [Lee, Lemma 3](https://arxiv.org/abs/1011.0173)
