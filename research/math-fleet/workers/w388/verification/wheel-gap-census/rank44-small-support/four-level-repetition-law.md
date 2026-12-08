# The number of large prime factors across the second transition

Let $F(R)$, $G_\theta(X)$ and the 40-prime product $D$ be as in [the full-period counting theorem](full-modulus-gap-statistics.md). Put $L=\log X$, $\ell=\log L$, $\delta=1-\theta$ and $\lambda=\delta\ell$. Assume $\delta>0$, $\delta\to0$ and $\delta L/\ell\to\infty$. This includes $\lambda$ tending to zero, any positive constant or infinity.

For $1\le r\le4$ and a squarefree $K$ with $44-r$ prime factors, define
\[
 F_r(K)=r!\,\#\{a\bmod K:\ (a,K)=1,\quad
         \#\{1\le i\le615:\ (a+i,K)=1\}=r\},
 \qquad
 C_r=\sum_{\omega(K)=44-r}\frac{F_r(K)}{K\prod_{p\mid K}\log p}.
\]
The sums are over squarefree integers. All four constants are finite and positive. Then, throughout the stated range,
\[
 G_\theta(X)\sim \frac{X\delta^{-43}}{L}
  \left(C_1+C_2\lambda+\frac{C_3}{2}\lambda^2+
                         \frac{C_4}{6}\lambda^3\right),
 \qquad C_4=\frac{48}{D\prod_{p\mid D}\log p}.
\]
One prime factor exceeds $\sqrt X$ with probability tending to one. The coefficient $C_1$ is the same as in the [first critical window](critical-full-period-window.md). As $\lambda\to\infty$ the cubic term comes from the forty compulsory small factors of the unique extremal core together with four varying primes. Its coefficient agrees with the fixed-$\theta$ formula as $\theta$ approaches one. For positive finite $\lambda$, all four levels contribute.

### Eliminating large labels from the coverage test

If $r$ distinct primes above 615 are added to $K$, none dividing $K$, the resulting 44-prime radical has exactly $F_r(K)$ starts. In a fixed unit phase $a\bmod K$, the surviving points among the next 615 positions have distinct residues modulo any added prime. There cannot be fewer than $r$ survivors, since at most $r-1$ new primes would then cover that same interval. Padding to rank 43 would contradict $H(43)=610$. For exactly $r$ survivors each added prime must serve a different survivor. The $r!$ bijections give distinct CRT lifts, and each preserves the unit start. More than $r$ survivors preclude a lift. In particular $F_r(K)\le615^{44}$ and the stated series converge by $\sum_p1/(p\log p)<\infty$. Taking $K$ to be $D$ with $4-r$ fixed additional primes greater than 615 proves positivity. For $r=4$ the classification forces $K=D$.

### A prime above the square root

Write $M=Kmp$ with $p>\sqrt X$, $K$ its remaining 43-prime radical and $m$ supported on $K$. For each $K$ the weight contains $F_1(K)$ times the same prime count as in the first critical-window proof. After normalizing by $X\delta^{-43}/L$, the candidate weight on $K$, before counting the final prime, is
\[
 F_1(K)\prod_{q\mid K}\frac{\delta}{q(1-q^{-\delta})}.
\]
For this approximation one may initially allow any 43 distinct primes $q\le\sqrt X$. We justify the constraint $Km\le\sqrt X$ below.

Keep the whole local weight for the finitely many $q\le615$. For $q>615$ use the identity
\[
 \frac{\delta}{q(1-q^{-\delta})}
  =\frac{\delta}{q}+\frac{\delta}{q(q^\delta-1)} .
\]
The second term is bounded by $1/(q\log q)$ and converges to it for each $q$. The first term on $615<q\le\sqrt X$ has mass $(1+o(1))\lambda$ by Mertens' theorem. Dividing it by its mass gives a prime escaping every fixed set and satisfying $\log q/L\to0$ in probability. Indeed the reciprocal-prime mass of $X^\eta<q\le\sqrt X$ is $O_\eta(1)$ for each fixed $\eta>0$, whereas the total is asymptotic to $\ell$.

Expand the product, selecting the first term on $j$ primes above 615. At most $j=3$ can contribute since the whole radical also has $p>\sqrt X$, and needs at least forty primes below 307. Normalize the $j$ selected prime measures to be probability measures. Their collision probability with one another or with a fixed set tends to zero, since their largest point mass tends to zero. The other prime weights, including those at $q\le615$, converge in total variation to the summable fixed weights $1/(q\log q)$. Thus the remaining $43-j$ prime radical is tight. Truncate it to a fixed finite collection, pass to the limit for the selected primes, then remove the truncation using the uniform bound on $F_1(K)$. By the preceding coverage test, adding these $j$ selected primes and the final prime gives exactly $F_{j+1}$ on the remaining radical. The unordered selection divides by $j!$. This yields $(C_{j+1}+o(1))\lambda^j/j!$ for this term in the expansion.

It remains to justify the prime-count approximation for these varying $K$. Under each normalized product above, the tight remaining radical and the at most three selected primes give $\log K/L\to0$ in probability. Given any $K$, the independently tilted powers with weights proportional to $m^{-\delta}$ satisfy $\mathbb E\log m\le43/\delta$. Hence $\log(Km)/L\to0$ in probability. When this holds, the prime count $\pi(X/(Km))-\pi(\sqrt X)$ divided by $X/(KmL)$ tends to one. The ratio is uniformly bounded wherever $Km\le\sqrt X$ and is set to zero outside that range. Bounded convergence in probability within each of the four normalized terms proves the approximation, including the omitted product constraint. Since there are just four terms and their coefficients are positive, their separate asymptotics give the claimed polynomial with relative error tending to zero.

### Moduli with no prime above the square root

There are finitely many possible supports $S$ composed of the prime divisors at most 615. The support theorem leaves at most four other primes. Factor $M=tP$, where $P$ is the product of the $r$ distinct primes above 615 that occur to the first power. The factor $t$ contains the complete small-prime part and all repeated large prime powers. Write $a_t$ for the associated repetition weight, temporarily allowing extra choices when upper-bounding sums and using $F\le615^{44}$. At $\sigma=1-\delta/3$,
\[
 \sum_t a_t t^{-\sigma}\ll \delta^{-(44-r)}.
\]
Each small labelled prime contributes $O(1/\delta)$ by geometric summation. Each repeated large slot contributes at most
\[
 \sum_{q>615}\sum_{e\ge2}q^{\theta(e-1)-e\sigma}
 =\sum_{q>615}\frac{q^{-1-\delta/3}}{1-q^{-2\delta/3}}
 \ll \delta^{-1}.
\]
For the last bound use $1/(1-e^{-z})\le1+1/z$, the integer sum $\sum_{n\ge2}n^{-1-\delta/3}=O(1/\delta)$, and the convergent prime series $\sum_q 1/(q\log q)$.

For $t>X^{1/20}$ the trivial bound $X/t$ for $P$ gives $O(Xe^{-\delta L/60}\delta^{-(44-r)})$, negligible since $\delta L/\ell\to\infty$. For the remaining $t$, products $P\le X^{3/4}$ contribute at most $O(X^{4/5}\delta^{-(44-r)})$. If instead $P>X^{3/4}$ and all its factors are at most $\sqrt X$, then at least two of its at most four primes exceed $X^{2/25}$. Sum the largest of these using the prime upper bound, which contributes $O(X/(tULq))$ when the second prime is $q$ and the product of the other $r-2$ primes is $U$. The expression vanishes if its upper endpoint is below $X^{2/25}$. Summing $1/q$ between $X^{2/25}$ and $\sqrt X$ costs $O(1)$, and the other primes cost $O(\ell^{r-2})$. This portion is therefore
\[
 O\!\left(\frac{X}{L}\delta^{-(44-r)}\ell^{r-2}\right)
 \quad(2\le r\le4).
\]
After division by $X\delta^{-43}(1+\lambda)^3/L$ it tends to zero, since $\delta^{r-1}\ell^{r-2}=\delta\lambda^{r-2}$. This completes the estimate for the complementary sector.
