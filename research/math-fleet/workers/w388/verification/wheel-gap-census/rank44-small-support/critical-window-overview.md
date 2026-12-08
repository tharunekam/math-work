# A uniform equivalent through the moving threshold

Let $L=\log X$, $\ell=\log L$, $\delta=1-\theta>0$, $u=\delta L$, and $\lambda=\delta\ell$. The constants $C_0,\ldots,C_4$ are the convergent series in the [first critical window](critical-full-period-window.md) and the [four-level law](four-level-repetition-law.md). Set $P(\lambda)=C_1+C_2\lambda+C_3\lambda^2/2+C_4\lambda^3/6$.

For **every** $\delta\to0$ with $u\to\infty$, the full-period weighted gap count has the uniform relative equivalent
\[
 G_{1-\delta}(X)\sim
    \frac{C_0}{43!} X^{1-\delta} L^{43}
    + \frac{X\delta^{-43}}{L}P(\lambda).
\]
When $u$ stays bounded, the first term alone gives the equivalent. For fixed $\theta$ see the [fixed-weight theorem](full-modulus-gap-statistics.md).

The proof of the prime-above-$\sqrt X$ sector in the four-level law holds as soon as $\delta\to0$ and $u\to\infty$. Indeed, the tilted smooth powers satisfy the uniform bound $\mathbb E(\log m/L)\le43/u$. After splitting the at most three selected prime labels into the summable and diffuse parts, $\log K/L\to0$ in probability in each normalized term. That sector consequently contributes $(1+o(1))X\delta^{-43}P(\lambda)/L$ without any additional restriction on $u/\ell$.

It suffices to treat sequences where $u/\ell$ remains bounded or tends to infinity, since every sequence has a subsequence of one of these types. In the latter case the complementary-sector estimate in the four-level law shows that all moduli without a prime above $\sqrt X$ contribute lower order than the second term. The first term is then lower order too, since $e^u/(Lu^{43})\to\infty$.

If $u/\ell$ is bounded, fix $0<a<1/2$ so that $a\limsup(u/\ell)<1$. Among moduli with all prime factors at most $X^a$ the geometric-majorant proof from the first critical window gives the equivalent $(C_0/43!)X^{1-\delta}L^{43}$. Its tail estimate uses $u e^{au}/L\to0$.

There remains the band in which the largest prime belongs to $(X^a,\sqrt X]$. Upper-bound it by marking any prime $p$ in this band. Its exponent $e$ is at most $1/a$. Put the remaining radical in $K$ and its extra powers in $m$. For $p>615$ the number of starts is $F_1(K)$, just as in the large-prime sector. If $e\ge2$, its weighted prime sum is bounded by
\[
 e^{-au(e-1)}
 \sum_{p\le(X/(Km))^{1/e}}p^{e-1}
 \ll_a e^{-au(e-1)}\,X/(KmL).
\]
The sum has no eligible prime when its upper endpoint is below $X^a$. Above that threshold the prime-count upper bound gives the estimate. If $e=1$, the prime count divided by $X/(KmL)$ is uniformly bounded whenever a label in the band exists, and is $o(1)$ when $\log(Km)=o(L)$ by the upper cutoff $\sqrt X$. Under the normalized tilted measure in each of the at most four nonzero expansion terms, this last condition holds in probability. For an upper bound one may include cases where a proposed prime divides $K$, since the original count only uses distinct primes. The intermediate band therefore has weight $o(X\delta^{-43}P(\lambda)/L)$, which proves the relative equivalent in the bounded-ratio case as well.

Finally, for bounded $u$ the factor $R^\delta$ in the normalized radical majorant is bounded by $e^u$ uniformly for $R\le X$. Direct dominated convergence gives the atomic equivalent even for $u\to0$. This last statement avoids using the second scale outside its range of validity.
