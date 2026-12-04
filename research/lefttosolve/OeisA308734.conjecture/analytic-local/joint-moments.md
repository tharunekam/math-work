# Uniform moments for the coupled local representation density

Use the notation of [the local factor calculation](inert-factors.md). For a finite product $M$ of powers of inert primes let $D_M(n)$ be the common-exponent average of the product of the normalized two-square counts. Let $n$ be uniform modulo $M$, independently conditioned if desired to occupy any fixed class modulo 8. The results below are uniform in the fixed two-adic choices $u=4^a,v=4^c$.

**Theorem.** For every $M$, $\mathbb E D_M=1$ and $\mathbb E D_M^r\le C_r$ for every fixed positive integer $r$, with $C_r$ independent of $M,a,c$. In particular, for at least $1/(4C_2)$ of residue classes $n\bmod M$ one has $D_M(n)\ge1/2$. Along a divisibility chain exhausting all inert prime powers, the $D_M$ converge almost everywhere and in $L^2$ of Haar measure on the product of the inert $p$-adic integer rings. The limit has mean 1 and exceeds or equals $1/2$ on a set of measure at least $1/(4C_2)$.

For the mean, first fix the exponents. Each normalized factor has mean 1 over $n$ at its prime, and CRT factors the average over $n$. For the second moment, take two independent exponent pairs with offsets $S,T$. At $q^e$ abbreviate $W=W_{q,e}$ and $L=1+1/q-W$. This loss has mean $1/q$, is supported on multiples of $q$, and is at most $1+1/q$. If $q\nmid S-T$, the two shifted losses have disjoint supports. Hence
$$
 \mathbb E_n W(n-S)W(n-T)=1-1/q^2 .
$$
If $q\mid S-T$, the mean is at most $1+1/q$ since either factor is bounded above by this number and the other has mean 1. These calculations hold at every precision, including at 3. Discard the subunit factors and bound the 3-factor by $4/3$. CRT on the target $n$ gives
$$
 \mathbb E_n D_M(n)^2\le\frac43\,
 \mathbb E_{S,T}\prod_{\substack{q\mid M,\ q>3\\q\mid S-T}}(1+1/q)
 \le\frac43\sum_{\substack{m\text{ squarefree}\\(m,30)=1}}
 \frac{1}{m\,\mathrm{ord}_m(9)}.
$$
Set $\mathrm{ord}_1(9)=1$. Indeed for any squarefree divisor $m$ of the product of the indicated primes, condition on the two exponents of $T$ and on $d$ in $S=u9^b+v25^d$. The congruence $S\equiv T\pmod m$ prescribes one residue for $9^b\bmod m$ since $u$ is invertible. Its probability is either 0 or $1/\mathrm{ord}_m(9)$. Common exponent sampling across the primes is essential in this argument; no pairwise independence assumption on the exponent periods enters.

For convergence, more generally for every fixed $A>0$ one has
$$
 \sum_{\substack{m\text{ squarefree}\\(m,30)=1}}
 \frac{A^{\omega(m)}}{m\,\mathrm{ord}_m(9)}<\infty .
$$
For $\mathrm{ord}_m(9)\le t$, $m$ divides $Q_t=\prod_{j\le t}(9^j-1)$ and $\log Q_t=O(t^2)$. Consequently the sum of $A^{\omega(m)}/m$ over this set is at most $\prod_{p\mid Q_t}(1+A/p)\ll_A(\log(2t))^A$. Here primes $p\le\max(3,\log Q_t)$ contribute the stated bound by Mertens’ product bound; the larger prime divisors contribute $O_A(1)$ to its logarithm since $\omega(Q_t)\le\log Q_t/\log2$. For completeness the needed product bound follows from the Euler product at $s=1+1/\log x$ and $\zeta(s)\le1+1/(s-1)$. The cost of replacing $p^{-s}$ by $p^{-1}$ for $p\le x$ in the logarithmic sum is at most $(s-1)\sum_{p\le x}(\log p)/p=O(1)$ by the elementary Chebyshev bound $\sum_{p\le y}\log p=O(y)$ and partial summation. Integrating the order cutoff bound against $dt/t^2$ proves convergence.

For $r\ge2$ use $r$ independent offsets $S_1,\ldots,S_r$. If their residues at $q$ are all distinct, the supports of the $r$ losses are disjoint, so the local correlation equals $(1+1/q)^{r-1}(1-(r-1)/q)\le1$. If any pair collides, bound the local correlation by $(1+1/q)^r$. After CRT this is at most the product, over all pairs, of $\prod_{q>3,\ q\mid M,\ q\mid S_i-S_j}(1+1/q)^r$, times $(4/3)^r$. Apply Hölder with exponent $\binom r2$ to these pair products. Each resulting expectation has the same congruence bound above, with an Euler weight $(1+1/q)^{r\binom r2}-1\le A_r/q$. The weighted order sum proves the moment bound. Finally the compatible densities form a martingale because projection $n\bmod M'\mapsto n\bmod M$ for $M\mid M'$ projects uniform root counts and the exponent averages. The $L^2$ bound gives the claimed convergence. Cauchy–Schwarz gives $1\le1/2+(\mathbb E D_M^2\,\Pr(D_M\ge1/2))^{1/2}$, also for the limiting density.

**Finite exponent boxes.** The same mean and pair correlation proof applies if $b$ is uniform in any interval of $B$ consecutive integers, and $d$ independently has any distribution on nonnegative integers. If all primes in $M$ are at most $z$, then
$$
 \mathbb E_n D_{M,B}(n)^2\le C+O\!\left(\frac{\log(2z)}{B}\right).
$$
Each possible residue class of $b\bmod\mathrm{ord}_m(9)$ has probability at most $1/\mathrm{ord}_m(9)+1/B$. The additional terms sum to at most $(4/3)B^{-1}\prod_{q\le z}(1+1/q)\ll\log(2z)/B$. This argument uses the actual offsets at 3 for finite $b$, bounding their local correlation separately. It yields positive-proportion results for targets uniformly distributed modulo $M$ even with $B$ only of order $\log z$. Such a modular average concerns a full period $M$, which can greatly exceed the real interval of candidate inputs.

## The product of marginal factors

Write $P_z(n)=\prod_{q\le z,\ q\equiv3\ (4)}K_q(n)$, using the stabilized one-prime factors. This is a different function from the common-exponent density. It has uniform positive and negative moments of **every fixed real order**. Indeed the loss bound gives $\mathrm{Var}(K_q)\le (1+1/q)/(q\max(h,k))\ll1/(q\log q)$ since $q\mid9^h-1$ implies $h\ge\log(q+1)/\log9$. The series over primes converges by Chebyshev and partial summation. At every inert $q>3$, $h\ge3$ because the prime divisors of $9-1$ and $9^2-1$ are only 2 and 5. Thus $2/3\le K_q\le1+1/q$; the factor at 3 is at least $1/3$. Taylor’s formula on this compact positive interval gives $\mathbb E K_q^t=1+O_t(\mathrm{Var}(K_q))$ for every real $t$. CRT gives independence of these *functions of the random target*, hence bounded moments for $P_z$ and density at most $C_t\varepsilon^t$ for $P_z<\varepsilon$, for any fixed $t>0$. The independent series of centered $\log K_q$ converges almost surely, since the variances sum and the means of $\log K_q$ are absolutely summable by the same Taylor estimate. Thus its product limit is positive and finite almost everywhere.

There is also a deterministic bound $P_z(n)\ge\exp(-C\sqrt z/\log(2z))$ for every integer $n$. Indeed $\log K_q\ge-C/h$. The number of primes of exact order $h$ for 9 is at most $h\log9/\log(h+1)$, since each divides $9^h-1$ and is at least $h+1$. The sum of $1/h$ over primes with $h\le\sqrt z$ is $O(\sqrt z/\log(2z))$. For the remaining primes it is at most $\pi(z)/\sqrt z$, of the same order. This bound supplies neither a positive constant for all cutoffs nor a lower bound for the common-exponent density.

The joint moment theorem supplies positive-measure local information even when the periods share factors or both bases have exceptional lifting at an inert prime. We have no lower bound for the full joint limit at **every** primitive integer $n$, and the local argument does not produce a pointwise global representation.
