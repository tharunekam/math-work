# Transcendence forced by infinitely many separated completions

For a finite set of distinct positive exponents write \(W_d(T)=\sum_{I\subseteq T}(d)_{|I|}2^{\sum I}\). Fix a finite exceptional base \(B\) such that \(A=W_3(B)\) has no finite ordinary representation. Let \(e_1<e_2<\cdots\) be the positive exponents selected by the infinite ordinary decoder of \(A\). These are determined by \(A\) alone. If \(L\) is a prefix, its next exponent is \(\nu_2(A-W_1(L))\), since insertion at \(e\) adds \(2^eW_2(L)\) with odd multiplier.

Suppose that for infinitely many finite exceptional tails \(U\), of a fixed size \(r\ge1\), there is an actual finite ordinary support \(S\) with \(W_1(S)=W_3(B\cup U)\), and that \(H=\min U\) tends to infinity. If \(\liminf \sum U/H=V<\infty\) along these completions, then
\[
                   \limsup_i \frac{e_{i+1}}{e_i}\ \ge\ 1+\frac1V.
\]
For a single additional mark this gives a ratio at least \(2\). For \(r\) marks all in \([H,CH]\) it gives at least \(1+1/(rC)\).

Put \(F(z)=\sum_i z^{e_i}\) and \(D=z\,d/dz\). For every nonzero rational polynomial \(P\), each of the following numbers is transcendental over \(\mathbb Q\) in the corresponding completion:

* \(P(D)F(1/q)=\sum_i P(e_i)q^{-e_i}\) for every integer \(q\ge2\), in the real numbers.
* \(P(D)F(p^a)=\sum_i P(e_i)p^{a e_i}\) for every prime \(p\) and positive integer \(a\), in the \(p\)-adic numbers.

Thus finding a single algebraic value on either list for a particular nonexact base proves that only finitely many of its completions can have any fixed tail size and bounded ratio of largest to smallest tail exponent. The hypotheses concern the actual integer moment equality, and allow all tail shapes and all ordinary cardinalities. This is a necessary condition on any infinite family. No algebraic decoder value for the adjacent two-mark base is asserted. The registered wide and narrow residuals of @kamijyojapan remain open. The moment representation is due to @RoaringRagnar.

## The cost of the common low prefix

Pass to successes with \(\sum U/H\to V\). All have the same ordinary low exponents below \(H\) as the decoder of \(A\): the exceptional tails contribute a multiple of \(2^H\), and the least undecided ordinary bit changes the moment by an odd multiple of its weight. Let \(j\) count those low marks. Its value tends to infinity, because the decoder is infinite. The full ordinary monomial and the upper bound on the exceptional moment give
\[
 j!\,2^{e_1+\cdots+e_j}
 \ \le W_1(S)=W_3(B\cup U)
 \ < (|B|+r+2)!\,2^{\sum B+\sum U}.
\]
Indeed after removing the full exceptional term, the normalized positive sum is less than \(2\) by the reciprocal expansion in [RemoteShellUniqueness.md](RemoteShellUniqueness.md). This also follows from reciprocals of distinct positive weights summing to less than one, and \(i!p^{\underline i}\ge p^i\) with \(p=|B|+r+2\). It follows that \(\sum_{i\le j}e_i\le (V+o(1))H\). The next decoder exponent satisfies \(e_{j+1}\ge H\).

If the asserted ratio bound failed, some \(1<\rho<1+1/V\) would bound all sufficiently late consecutive ratios. Pick \(m\) with \(\sum_{k=1}^m\rho^{-k}>V\). Once \(j\) is large, the preceding \(m\) terms give
\[
 \sum_{i\le j}e_i \ \ge e_{j+1}\sum_{k=1}^m\rho^{-k}
 \ \ge H\sum_{k=1}^m\rho^{-k}.
\]
This contradicts the upper bound. In particular any fixed \(0<\delta<1/V\) gives infinitely many consecutive exponents \(E,E'\) with \(E'>(1+\delta)E\).

## The real and nonarchimedean specializations

Scale \(P\) to have integral coefficients. Its sign is constant and its values nonzero for all sufficiently large positive arguments; write \(d=\deg P\). In the real case write \(Y=q^E\) and \(X=\sum_{e_i\le E}P(e_i)q^{E-e_i}\). For \(\alpha=\sum_iP(e_i)q^{-e_i}\),
\[
 0<|\alpha-X/Y|\ll_{P,q}(E')^d q^{-E'}.
\]
This is \(O(q^{-(1+\delta/2)E})\) at the chosen gaps, also when \(E'/E\) is unbounded. If \(\alpha\) is rational, its distance to the different rational \(X/Y\) is at least \(1/(cY)\) for a fixed denominator \(c\). To exclude algebraic irrational \(\alpha\), reduce \(X/Y=x/y\). The denominators \(y\) are supported on the primes of \(q\) and tend to infinity on a subsequence, since there are infinitely many distinct convergents. The estimate is \(O(y^{-1-\delta/2})\). Apply the two-dimensional \(S\)-adic Subspace Theorem with forms \(x-\alpha y,y\) at infinity and the coordinate forms at all primes dividing \(q\). The product is at most \(|x-\alpha y|\): the product of the nonarchimedean factors of \(y\) is exactly \(1/y\). The height is comparable to \(y\). Infinitely many such primitive pairs would lie in a single rational line. Their limit would then be rational.

For the \(p\)-adic case put \(X=\sum_{e_i\le E}P(e_i)p^{a e_i}\). These integers eventually have strictly increasing absolute value, since the coefficients eventually have one sign. They satisfy \(|X|\ll_{P,p,a} (1+E)^d p^{aE}\), while for \(\beta=\sum_iP(e_i)p^{a e_i}\) one has \(|\beta-X|_p\le p^{-aE'}\). If \(\beta\) were algebraic, take the coordinate forms at infinity and the forms \(x-\beta y,y\) at \(p\) on the primitive vectors \((X,1)\). The product is at most \(O((1+E)^d p^{-a\delta E})\), hence at most \(H(X,1)^{-\epsilon}\) for some fixed \(\epsilon>0\). The theorem would put infinitely many distinct vectors \((X,1)\) on a rational line through the origin, which is impossible. This argument includes rational \(\beta\). [Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

The two types of specializations have different bases and absolute values. For a fixed evaluation point in either family the conclusion for all \(P\) implies rational linear independence of \(1,F,DF,D^2F,\ldots\) at that point. The [exact arithmetic replay](verify_decoder_gap_transcendence.py) checks the population, geometric and digit-tail estimates; the transcendence implication uses the theorem cited above.
