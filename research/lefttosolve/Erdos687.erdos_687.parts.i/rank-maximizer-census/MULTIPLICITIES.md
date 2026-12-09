# Multiplicity of an extremal physical interval

For a positive physical start $a$, let $N_k(a)$ count squarefree moduli with $k$ prime factors for which $a$ and $a+H(k)$ are consecutive units. The preceding [location theorem](PHYSICAL-STARTS.md) characterizes the event $N_k(a)>0$. Here the same computation determines the typical **number** of such moduli, including its fluctuations.

## Exact finite formula

Let $m=(H(k)-2)/2$. For an integer $n>1$, let $\omega_{\ge m}(n)$ be the number of distinct prime divisors at least $m$. For each of the original normalized states $C$ in [the phase classification](README.md), write $F_C$ for its congruence conditions on the positive left endpoint and $T_C$ for its physical offsets $2i$ occupied by anonymous rows. Then
$$
N_k(a)=\sum_{C:a\in F_C}\ \prod_{t\in T_C}\omega_{\ge m}(a+t).
$$
For each summand a choice takes one prime divisor from each hole. A prime at least $m$ meets at most one of the $m$ half-indices. The choices produce distinct maximizing moduli, since the fixed small primes and their phases are determined by the modulus and $a$, and each chosen large prime covers just one hole. Conversely any maximizing modulus recovers its entire normalized state and all its choices. A product over no holes is one.

Here the sum ranges over all 12,186 normalized states at the fourteen ranks collectively; compressing the sum to the 102 systems would generally change its finite value. Compression preserves its **highest degree and all summands of that degree**. If $F_C$ is obtained by adding at least one further prime congruence to $F_B$, $C$ has fewer free positions than $B$. Two states having exactly the same fixed prime classes have exactly the same free positions, since these are precisely the sites missed by those classes. This proves the assertion.

## Limit theorem on each periodic class

Fix an exact pattern of membership in the retained systems, of positive density. Write $d$ for the largest number of holes among the active systems and $\lambda$ for the number of these systems with exactly $d$ holes. For each offset $t$ let $c_t$ count how many of the $\lambda$ systems contain $t$ among their holes, and put $V=\sum_t c_t^2$. With $a$ uniform among the integers $1\le a\le X$ in that membership class and $L=\log\log X$, we have
$$
\frac{N_k(a)-\lambda L^d}{L^{d-1/2}}\ \Longrightarrow\ \mathcal N(0,V),\qquad d>0.
$$
If $d=0$, the count equals $\lambda$ at every start of the class. The distribution over classes is a finite mixture with exact rational weights. The [spectrum](multiplicity-spectrum.json) reports unconditional natural densities in the positive integers, so dividing by the total start density gives probabilities conditional on being a maximum-gap start.

For example at rank 27 the three possible triples $(d,\lambda,V)$ are $(2,1,2),(3,1,3),(3,2,10)$. The last variance comes from two three-hole states sharing two offsets. Rank 39 has $(0,1,0),(0,2,0),(1,1,1),(1,2,2),(1,2,4),(1,4,8)$. In particular two different components with the same linear leading term $2L$ have variances two and four at the $\sqrt{L}$ scale.

### Proof for fixed shifted arguments

On each fixed arithmetic progression, the vector of counts $\omega_{\ge m}(a+t)$ over any fixed collection of **distinct** offsets, after subtracting $L$ coordinatewise and dividing by $\sqrt L$, tends to a vector of independent standard Gaussians. The following argument gives the required elementary fixed-shift case of the multivariate Erdős–Kac method. For the general theory see [El-Baz, Loughran and Sofos, *Transactions of the AMS* 375 (2022), 3089–3128](https://doi.org/10.1090/tran/8545).

Omit the finitely many primes dividing the progression modulus, below $m$, or dividing one of the nonzero offset differences. Truncate the remaining primes at $y=X^{1/L^{1/4}}$. For all $a\le X$, each shifted argument has at most $\log(X+\max |t|)/\log y=O(L^{1/4})$ omitted prime divisors above $y$. The prime harmonic sum through $y$ is $\log\log y+O(1)=L+o(\sqrt L)$ by Mertens' theorem.

Model each remaining prime $p$ by an independently uniform residue modulo $p$. Within that prime the events for the distinct offsets have probability $1/p$ and are mutually exclusive. In a monomial involving at most $r$ primes, CRT gives the corresponding actual moment on the progression to within $O_{r,P}(1/X)$, for fixed progression modulus $P$. This holds for repeated primes as well, by enforcing the consistent constraints once, and inconsistent constraints give zero under both laws. Centering the variables contributes only finitely many terms per monomial. The total $r$th moment error is $O_{r,P,T}(y^r/X)=o(1)$ for every fixed $r$.

The independent model has marginal variance $L+o(L)$ and cross covariance $O(\sum_p p^{-2})=O(1)$. For any fixed linear combination, each prime contributes a bounded random variable with every fixed positive-order absolute moment $O_{r,T}(1/p)$ after centering (from order two onward). Consequently all cumulants of order $r\ge3$ in the independent sum are $O_{r,T}(L)$, and vanish after division by $L^{r/2}$. The Gaussian moment criterion and Cramér–Wold give the joint limit. Adding back the truncated tail does not change the limit. An exact membership pattern is a finite union of fixed progressions; all have this same joint law.

In the exact product formula, the linear term from the $\lambda$ degree-$d$ products is $L^{d-1}\sum_t c_t(\omega_{\ge m}(a+t)-L)$. All higher products of centered counts are $O_{\mathbb P}(L^{d-1})$, and every remaining lower-degree term is of that order as well; there are only finitely many states. This gives the stated variance and limit. The finite spectrum was computed by exact inclusion–exclusion in each mandatory-prime class and checked against a separate recursive conditioning algorithm.

## Explicit first witnesses

[First-witness data](first-witnesses.json) give one rank-$k$ squarefree modulus realizing the **first** positive start at each of the fourteen ranks. The verifier checks every offset of each interval with ordinary integer gcd, including the two endpoints, and tests every small prime by trial division. For larger factors it verifies recursively supplied Pocklington certificates. In particular the rank-37 witness uses the 57-digit prime $530003979415329819519690107830486783655924342091830585669$.

For each certificate of an integer $n$ the checked prime powers form a product $F\mid n-1$ with $F^2>n$. For every prime $q\mid F$ it verifies $a^{n-1}=1\pmod n$ and $\gcd(a^{(n-1)/q}-1,n)=1$ for the supplied base $a$. For every prime divisor $p$ of $n$, the multiplicative order of that base modulo $p$ contains the full $q$-part of $n-1$. It follows that $F\mid p-1$ and $p>\sqrt n$, which proves $n$ is prime. The preliminary factor search is outside the verification.

The [108-term formula](COMPRESSED-MULTIPLICITY.md) recovers the same finite multiplicity from the 102 physical systems using ordinary prime-factor counts and six explicit overlap corrections.
