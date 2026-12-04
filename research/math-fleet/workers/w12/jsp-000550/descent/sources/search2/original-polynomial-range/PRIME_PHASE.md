# Uniform reciprocal phases on primes at polynomial height

Write $e(z)=\exp(2\pi iz)$. Fix real constants $\gamma>0$ and $B>1+\gamma$. For some $\sigma(\gamma,B)>0$, uniformly in real $T$ with $P^{1+\gamma}\le |T|\le P^B$ and every interval $I\subseteq(P,2P]$,
\[
 \left|\sum_{p\in I,\ p\ {\rm prime}}(\log p)e(T/p)\right|
       \ll_{\gamma,B} P^{1-\sigma(\gamma,B)}.                 \tag{1}
\]
We give a proof to fix the uniformity in both ends of the frequency range. All choices of exponents below depend only on the fixed range parameters. This proof uses the primary statements [1, Theorem 1] and [2, Lemma 2.2].

## An integer-sum estimate

Let $P^{1/4}\le M\le 2P$, $P^\beta\le F=|C|/M\le P^D$ with fixed $\beta>0,D>\beta$. On every interval $J\subseteq[M,2M]$,
\[
                  \sum_{j\in J\cap\mathbb Z}e(C/j)\ll M P^{-\eta}
                                                               \tag{2}
\]
for some $\eta(\beta,D)>0$. Choose an integer $r>4(D+2)$, $r\ge3$. Up to conjugation, the $r$th derivative of the phase is positive and lies between $\lambda=r!F/(2^{r+1}M^r)$ and $2^{r+1}\lambda$. Allowing integer translations of the summation interval and an endpoint term only changes these fixed constants. In particular $\lambda\ll_r P^{-2}$.

Put $\theta=\min(1/16,\beta/(4r))$. An interval with fewer than $MP^{-\theta}$ integer terms is bounded trivially. Otherwise let $N$ be its number of terms. The derivative estimate [1] after translation is
\[
 \ll_{r,\varepsilon} N^{1+\varepsilon}\left(
     \lambda^{1/[r(r-1)]}+N^{-1/[r(r-1)]}
          +(N^r\lambda)^{-2/[r^2(r-1)]}\right).
\]
Here $N\ge P^{1/4-\theta}$ and $N^r\lambda\gg_r P^{\beta-r\theta}$. All three factors in parentheses save a fixed positive power of $P$. Choose $\varepsilon$ sufficiently small relative to this saving to obtain (2).

## Sums with von Mangoldt weights

Apply the decomposition in [2, Lemma 2.2] at $P$ to $g(d)=1_I(d)e(T/d)$. Each of its six coefficient sequences is $O_\varepsilon(d^\varepsilon)$. For the two type I sums the outer variable is $m\le P^{1/3}$, with inner variable $n\in(P/m,2P/m]$, possibly restricted by $mn\in I$. In (2) take $M=P/m, C=T/m$, so $F=|T|/P\in[P^\gamma,P^{B-1}]$. The optional weight $\log n$ costs at most $O(\log P)$ by partial summation, since (2) holds for subintervals. Summing $P/m$ over $m$ and choosing the coefficient exponent sufficiently small leaves a fixed power saving against $P$.

For a type II sum split $m\asymp M, n\asymp N$ into dyadic intervals so that $MN\asymp P$, with both variables between $P^{1/3}$ and $P^{2/3}$. Apply Cauchy–Schwarz in $m$ to remove its coefficient. After expanding in $n_1,n_2$, the phase in $m$ is $C/m$ with $C=T(1/n_1-1/n_2)$. The simultaneous conditions $mn_1,mn_2\in I$ restrict $m$ to one interval. The prefactor from Cauchy–Schwarz is $O_\varepsilon(M P^{2\varepsilon})$ for the squared sum; the product of the two remaining coefficients is $O_\varepsilon(P^{2\varepsilon})$.

There are $O(N+N^2P^{-\gamma/2})$ ordered pairs with $|n_1-n_2|\le NP^{-\gamma/2}$. For these use the trivial bound $O(M)$ on the remaining sum. Otherwise
\[
  |C|/M\asymp (|T|/P)|n_1-n_2|/N,
\]
which is between $P^{\gamma/3}$ and $P^B$ for large $P$. Apply (2). The square of this dyadic sum is therefore
\[
 \ll_{\varepsilon,\gamma,B}(MN)^2P^{4\varepsilon}
               (N^{-1}+P^{-\gamma/2}+P^{-\eta}).
\]
Choose $\varepsilon$ small and sum over $O((\log P)^2)$ dyadic blocks. This proves a power saving for the von Mangoldt sum. The total weight of powers of primes with exponent at least two in $(P,2P]$ is $O(\sqrt P(\log P)^2)$, proving (1).

## References

1. D. R. Heath-Brown, *A new k-th derivative estimate for exponential sums via Vinogradov's mean value*, Proc. Steklov Inst. Math. 296 (2017), 88–103. Theorem 1 on p. 3 of the author's preprint gives the estimate used in (2). https://arxiv.org/pdf/1601.04493
2. K. Liu, J. Wu and Z. Yang, *A variant of the prime number theorem*, Indagationes Mathematicae 33 (2022), 388–396. Lemma 2.2 on pp. 2–3 of the authors' preprint gives the Vaughan decomposition including the ranges, logarithmic weight and coefficient bounds. https://arxiv.org/pdf/2105.10844
