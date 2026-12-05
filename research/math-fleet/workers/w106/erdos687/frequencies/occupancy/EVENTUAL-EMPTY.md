# Eventual empty-window order under common prime extensions

Take two experiments with integer sites in intervals of length at most $h$, each shifted uniformly over a full period of its own modulus. Let $K_i$ count the sites coprime to the modulus in experiment $i$. If the means agree and $\operatorname{Var}(K_2)>\operatorname{Var}(K_1)$, the second experiment eventually has **strictly more empty windows as a proportion of its period** after the same primes are added to both moduli. The primes must be distinct, greater than $h$, divide neither original modulus, and have divergent reciprocal sum. The threshold can depend on the starting experiments and the primes.

The comparison has an exact leading term and extends to every occupancy bin. It also explains how a strict deficit can occur at finite stages. For length 10 modulo 21 versus length 11 modulo 231, five common primes always leave an empty-window deficit. Six suffice to reverse it. In one family of sixth primes, the change of sign occurs exactly at 3779.

## The binomial moments after adjoining primes

Write $M_j=\mathbb E\binom Kj$, with $M_0=1$. For a finite set $T$ of admissible common primes, let $K^{(T)}$ be the count after their product is adjoined to the old modulus. Put $\rho_j(T)=\prod_{q\in T}(1-j/q)$. Then
$$
\mathbb E\binom {K^{(T)}}j=M_j\rho_j(T).
$$
To see this, fix an old shift and any $j$ of its surviving sites. At a new prime $q$ they occupy $j$ distinct residue classes, since their offsets have diameter at most $h-1<q$. Exactly $q-j$ of the $q$ lifts preserve all of them. The Chinese remainder theorem makes the choices independent over the new primes. Sum over the $j$-subsets and average over old shifts. This argument includes $j=0$ and the empty set of primes.

Consequently, for every bin $0\le \ell\le h$,
$$
\Pr(K^{(T)}=\ell)=\sum_{j=\ell}^{h}(-1)^{j-\ell}\binom j\ell M_j\rho_j(T).
$$
Indeed, evaluating the right side before averaging uses $\binom kj\binom j\ell=\binom k\ell\binom{k-\ell}{j-\ell}$. Summing with alternating signs gives 1 if $k=\ell$ and 0 otherwise.

## Which term determines the sign?

Write $\Delta$ for experiment 2 minus experiment 1. Let $T_n$ consist of the first $n$ primes in an admissible sequence with $\sum_q1/q=\infty$. At bin $\ell$, take the least $s\ge\ell$ for which $\Delta M_s\ne0$. If all these differences vanish, the bin probabilities agree for every finite extension. Otherwise
$$
\lim_{n\to\infty}\frac{\Delta\Pr(K^{(T_n)}=\ell)}{\rho_s(T_n)}
=(-1)^{s-\ell}\binom s\ell\Delta M_s .
$$
For $j>s$ the ratio $\rho_j/\rho_s$ is a product of $1-(j-s)/(q-s)$. It is at most $\exp(-(j-s)\sum_{q\in T_n}1/(q-s))$, which tends to zero. Only finitely many moments occur.

At the empty bin the coefficient of the first differing moment is $(-1)^s$. Equal means imply $\Delta M_0=\Delta M_1=0$ and $\Delta M_2=\Delta\operatorname{Var}(K)/2$. In particular,
$$
\Delta\Pr(K^{(T_n)}=0)\sim
\frac{\Delta\operatorname{Var}(K)}2\prod_{q\in T_n}(1-2/q)
\qquad\bigl(\Delta\operatorname{Var}(K)>0\bigr).
$$
There is also a finite sufficient test. The sign is already positive whenever
$$
\left(\sum_{j=3}^{h}|\Delta M_j|\right)\prod_{q\in T}(1-1/(q-2))
<\Delta M_2 .
$$
This follows by bounding each higher-moment ratio by the displayed product. For the [interval prime-insertion comparison](SHAPE-VARIANCE.md), use lengths $p-1$ modulo $N$ and $p$ modulo $pN$. When $p$ is prime, $p\nmid N$, and $N$ has a prime factor below $p$, the means agree and the variance strictly increases. The eventual strict empty-window comparison therefore applies to each of those pairs, including odd primorial insertions. It concerns the extended moduli. The starting pair need not have a strict empty-bin inequality.

## Five primes cannot reverse the sparse deficit

Use length 10 modulo 21 for experiment 1 and length 11 modulo 231 for experiment 2. For $R=\prod_{q\in T}q$ let $S(T)$ be 231 times $R$ times the difference of empty-window probabilities. Equivalently $S(T)$ is the number of empty starts in the second period minus eleven times the number in the first. Direct counts in the two original periods give the following moment differences.

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $d_j=231\Delta M_j$ | 0 | 0 | 18 | 94 | 199 | 216 | 124 | 34 | 3 |

All higher entries vanish. The empty-bin formula gives $S(T)=\sum_j(-1)^j d_j\prod_{q\in T}(q-j)$. For $m=0,\ldots,6$ the coefficients $c_m=\sum_j(-1)^j d_j(-j)^m$ are $0,0,0,0,-24,2400,-55560$. In an extension by $n$ primes the coefficient $c_m$ multiplies the elementary symmetric polynomial of degree $n-m$ in the primes, for $0\le m\le n$. This yields:

| Number of common primes | Exact scaled difference $S(T)$ |
| ---: | --- |
| 0 through 3 | $0$ |
| 4 | $-24$ |
| 5 | $24(100-\sum q)$ |
| 6 | $24(100\sum q-\sum_{q<r}qr-2315)$ |

Any five distinct primes above 11 sum to at least $13+17+19+23+29=101$. Every such five-prime extension therefore still has a strict empty-window deficit. For these five smallest primes and any sixth prime $q>29$, the exact six-prime difference is **$24(3779-q)$**. The prime 3779 gives exact equality. The sixth prime 31 gives a strict excess, so six is the least possible number of admissible primes giving a positive empty-bin difference.

| Last prime appended in increasing order | Empty starts at length 10 | Empty starts at length 11 | $S(T)$ |
| ---: | ---: | ---: | ---: |
| Initial, 13, 17, or 19 | 0 | 0 | 0 |
| 23 | 24 | 240 | $-24$ |
| 29 | 2,904 | 31,920 | $-24$ |
| 31 | 234,048 | 2,664,480 | $89,952$ |

At 31 the period lengths are 1,823,277,183 and 20,056,049,013. To check persistence, take the difference of the expected payoffs $(K-t)_+$ at each integer threshold. In units of $1/(231R)$ the values at $t=0,\ldots,7$ are
$$
0,\quad 89952,\quad 5936784,\quad 70168116,\quad
260340028,\quad 340659275,\quad 142254090,\quad 10758825.
$$
All higher thresholds give zero. Together with the equal means, these inequalities give convex order. The [threshold recurrence](LATE-PRIMES.md) preserves it under every further finite set of admissible primes, in any order. At $t=1$ the inequality stays strict because the coefficient on the old value is positive. For equal means this threshold difference equals the empty-bin probability difference, by $(K-1)_+=K-1+\mathbf1_{K=0}$.

Run **python3 -I check_eventual_empty.py** from this directory. The [exact-integer verifier](check_eventual_empty.py) compares the moment formula against direct gcd enumeration for 672 full histograms over all shapes in four sites. For the sparse example it computes the initial full periods directly, then checks every bin at all six stages by both moment inversion and the one-prime histogram recurrence.
