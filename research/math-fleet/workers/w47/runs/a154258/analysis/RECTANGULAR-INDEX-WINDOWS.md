# Prime representations in independently growing ordinary and squared index windows

Fix an even modulus \(K\ge2\), an input class \(a\bmod K\), and \(P=\mathrm{lcm}(6,\pi_F(K))\), where \(\pi_F\) is the full Fibonacci state period. Let \(g\) count the pairs \(i,j\bmod P\) such that \(F_i\) or \(F_j\) is odd and \(\gcd(a-F_i-F_j^2,K)=1\). For an odd modulus apply the theorem to its two parity lifts. Let \(A,B\to\infty\) be arbitrary functions of \(X\) with \(\max(A,B)=o(\log X)\). For \(X<n\le 2X\) count original A154258 representations with \(2\le s\le A,\ 2\le t\le B\).

If \(g=0\), this rectangle contains no representations in the input class for all large \(X\), since any possible prime would divide \(K\) whereas all shifts are \(X^{o(1)}\).

If \(g>0\) and \(AB=o(\log X)\), the number of distinct represented integers in the input class is asymptotic to
\[
\frac{g}{P^2\varphi(K)}\frac{XAB}{\log X}.
\]
A proportion tending to one of those integers have exactly one ordered representation in the rectangle. Their index pairs \((s/A,t/B)\) converge to uniform area measure on the unit square. Independently, the phase pair modulo \(P\) is asymptotically uniform among the \(g\) supported phases.

If \(g>0\) and \(AB\ge c\log X\) for a fixed positive \(c\), a positive proportion of every sufficiently large dyadic interval has at least \(c_{K,a}AB/\log X\) distinct representing primes in the rectangle. The proportion may depend on \(c,K,a\). For example the critical window allows \(A=(\log X)^{1/5},B=(\log X)^{4/5}\), or the two exponents interchanged.

For the original integers with only parity specified, \(K=2\) and \(P=6\). Each input parity admits 16 of the 36 phase pairs: both Fibonacci values odd for odd inputs, exactly one odd for even inputs. Thus each parity contributes asymptotically \((4/9)XAB/\log X\) in the subcritical range, and the combined coefficient is \(8/9\). For instance \(A=\lfloor(\log X)^{1/3}\rfloor,\ B=\lfloor(\log X)^{1/2}\rfloor\) gives asymptotic \((8/9)X/(\log X)^{1/6}\) distinct represented inputs with these bounds, with an asymptotic half on each parity.

## An elementary weighted-difference estimate

For \(h>0\) put \(w(h)=\prod_{q\mid h}(1+1/q)\), over primes \(q\). The rank of apparition \(z(d)\) satisfies \(d\mid F_j\) exactly when \(z(d)\mid j\) by strong divisibility and periodicity. We have \(\sum_{1\le j\le L}w(F_j)\ll L\). Indeed, expanding \(w\) gives \(\sum_{d\mid F_j}\mu^2(d)/d\). When \(z(d)\le y\), its primes all divide \(U=\prod_{j\le y}F_j\) and \(\log U=O(y^2)\). Mertens' bound on primes through \(y^3\) gives \(\prod_{q\mid U,q\le y^3}(1+1/q)\ll\log(2y)\); the remaining ones have \(\sum 1/q\le(\log U)/((\log2)y^3)\). Therefore \(\sum_{z(d)\le y}\mu^2(d)/d\ll\log(2y)\), and partial summation gives \(\sum_d\mu^2(d)/(d z(d))<\infty\). Also \(\sum_{j\le L}w(L_j)\ll L\) for the Lucas numbers because \(L_j\mid F_{2j}\).

For \(j>k\) in one class modulo 4 the even integer \(v=(j-k)/2\) and \(u=(j+k)/2\) satisfy \(F_j-F_k=F_v L_u\). For \(j,k\) of the same parity, \(F_j^2-F_k^2=F_{j+k}F_{j-k}\). These identities follow from Binet's formula. The weights of each product are bounded above by the product of the weights. In each identity the map of the indices to the two subscripts on the right is injective. Summing the factorized majorant gives a total weight \(O(D^2)\) for all off-diagonal differences of either type within the first \(D\) indices in the indicated congruence class.

To compare different translates, set \(D=\max(A,B)\). If \(B\ge A\), group shifts by ordinary index and squared-index parity. Otherwise group by squared index and ordinary-index class modulo 4. This gives \(O(\min(A,B))\) groups which are translates of the sequences above. For each modulus \(d\), let \(u_r,v_r\) count two groups' occupancies modulo \(d\), including their translations. Then \(\sum_r u_rv_r\le(\sum_r u_r^2+\sum_r v_r^2)/2\). Choose \(H=\exp(O(D))\) bounding every absolute nonzero shift difference. Expand \(w\) into squarefree divisors through \(H\) and apply the occupancy inequality. On either side the diagonal gives \(O(D\log H)=O(D^2)\) and the off-diagonal gives \(O(D^2)\) by the two identities. Thus, for the whole rectangle,
\[
\sum_{h\ne h'}w(|h-h'|)\ll (AB)^2,
\]
even if distinct shifts are counted with their ordered index multiplicities.

At most \(O(\min(A,B)+1)\) index pairs need to be discarded to make all remaining shifts distinct. Beyond a fixed threshold, the union of the ordinary values \(F_s\) and squared values \(F_t^2\) is multiplicatively separated. Within each sequence use its successive ratios. Across the two, the possible limiting ratios near one are \(\sqrt5\,\phi^j\), \(j\in\mathbb Z\), uniformly separated from one because \(\phi<\sqrt5<\phi^2\). Choose a fixed \(\delta>0\) small enough that the intervals \([v,(1+\delta)v]\) for the large terms of this union are disjoint. When the smaller summand is at most \(\delta\) times the larger, the shift thereby determines its larger summand and type, hence the other summand and both indices. The remaining comparable pairs have \(|s-2t|\le C\) by Binet and number \(O(\min(A,B)+1)\). Finitely many small dominant terms change the bound by a constant.

## First and second moments

The number of eligible unit pairs is \(gAB/P^2+O_K(A+B)\). On each such pair with shift \(h=X^{o(1)}\), the prime number theorem in the fixed reduced class \(a-h\bmod K\) yields \((1+o(1))X/(\varphi(K)\log X)\) primes in \((X-h,2X-h]\), uniformly over the shifts. Pairs in nonunit classes contribute nothing for large \(X\). This gives the first moment of ordered pairs, and of distinct shifts after the preceding discard. The lost ordered pairs contribute \(O_K(X(\min(A,B)+1)/\log X)\).

For two distinct shifts the Brun upper-bound sieve bounds the number of simultaneous large odd primes by \(O(X w(|h-h'|)/\log^2 X)\). An odd difference has no such pair. Hence the second factorial moment for distinct shifts is \(O(X(AB)^2/\log^2 X)\). In the subcritical range this and the discarded repeated shifts are little-o of the first moment. This proves the count and uniqueness. Applying the same estimates to specified phase pairs and normalized subrectangles gives the distribution statement. In the other range the full second moment is \(O(X(AB/\log X+(AB/\log X)^2))\). The second-moment lower-tail inequality yields the asserted positive proportion with many distinct primes.

These are counts of integers in growing intervals. The pointwise A154258 assertion remains open.

The Brun estimate appears in Ballot and Luca, *On the sumset of the primes and a linear recurrence*, Acta Arithmetica 161 (2013), proof of Lemma 17, pp. 44–45, [DOI](https://doi.org/10.4064/aa161-1-3). Mertens' product bound is stated in Lichtman, *Mertens' prime product formula, dissected*, Integers 21A (2021), [Theorem 1.1](https://math.colgate.edu/~integers/graham17/graham17.pdf).
