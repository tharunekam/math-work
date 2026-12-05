# Eventual empty-window order under common prime extensions

Take two experiments with integer sites in intervals of length at most $h$, each shifted uniformly over a full period of its own modulus. Let $K_i$ count the sites coprime to the modulus in experiment $i$. If the means agree and $\operatorname{Var}(K_2)>\operatorname{Var}(K_1)$, the second experiment eventually has **strictly more empty windows as a proportion of its period** after the same primes are added to both moduli. The primes must be distinct, greater than $h$, divide neither original modulus, and have divergent reciprocal sum. The threshold can depend on the starting experiments and the primes.

The comparison has an exact leading term and extends to every occupancy bin. It also explains how a strict deficit can occur at finite stages. For length 10 modulo 21 versus length 11 modulo 231, five common primes always leave an empty-window deficit. Six suffice to reverse it. In one family of sixth primes, the change of sign occurs exactly at 3779.

## The binomial moments after adjoining primes

Write $M_j=\mathbb E\binom Kj$, with $M_0=1$. For a finite set $T$ of admissible common primes, let $K^{(T)}$ be the count after their product is adjoined to the old modulus. Put $\rho_j(T)=\prod_{q\in T}(1-j/q)$. Then
$$
\mathbb E\binom {K^{(T)}}j=M_j\rho_j(T).
$$
To see this, fix an old shift and any $j$ of its surviving sites. At a new prime $q$ they occupy $j$ distinct residue classes, since their offsets have diameter at most $h-1<q$. Exactly $q-j$ of the $q$ lifts preserve all of them. The Chinese remainder theorem makes the choices independent over the new primes. Sum over the $j$-subsets and average over old shifts. This argument includes $j=0$ and the empty set of primes.

The [Lean proof for integer windows](LatePrimeMoments.lean) gives the one-prime identity at each old start and after summing over its whole period. It allows every natural moment order, including orders above the window width. Dividing the integer identity by the new period gives the normalized factor $1-j/q$ for $j\le h<q$.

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

## When can a common extension give convex order?

For two equal-mean laws, the following criterion characterizes when the second can dominate the first in convex order after finitely many admissible common primes. Either all the moment differences vanish, or, writing $m$ for the largest index with $\Delta M_m\ne0$, **every one of $\Delta M_2,\ldots,\Delta M_m$ must be strictly positive**. If this condition holds, every admissible sequence with divergent reciprocal sum reaches convex order after finitely many steps. If it fails, no finite set of admissible primes gives convex order in that direction.

For the proof let $D_t(T)=\Delta\mathbb E(K^{(T)}-t)_+$ for integer $t\ge1$. Equal means persist under every extension. On a finite integer support, nonnegative $D_t$ for all $t$ are equivalent to convex order. A convex function on the support is affine plus a nonnegative linear combination of these hinges, by taking its second differences.

For $j\ge2$, expanding the binomial polynomial in this hinge basis gives
$
\Delta M_j\,\rho_j(T)=\sum_{t=j-1}^{h-1}\binom{t-1}{j-2}D_t(T).
$
Indeed, the second difference of $\binom kj$ at $t$ is $\binom{t-1}{j-2}$, and its affine part vanishes. If $m$ is the highest nonzero moment difference and all hinges are nonnegative, the displayed sum for $j=m$ contains a strictly positive hinge with $t\ge m-1$. This same hinge has a positive coefficient for every $2\le j\le m$. This proves necessity since all $\rho_j(T)>0$.

Conversely, binomial inversion for the hinge function gives
$
D_t(T)=\sum_{j=t+1}^{h}(-1)^{j-t-1}\binom{j-2}{t-1}\Delta M_j\,\rho_j(T).
$
The coefficient is the $j$th forward difference of $(k-t)_+$ at zero. Equivalently, its generating polynomial coefficients follow from the binomial transform of the series $z^{t+1}/(1-z)^2$, which gives $z^{t+1}/(1+z)^t$. For $1\le t<m$ the first term has positive coefficient 1 and moment difference $\Delta M_{t+1}>0$. All later terms are negligible relative to $\rho_{t+1}$ along any divergent-reciprocal sequence. There are only finitely many thresholds. Those at and above $m$ vanish identically, so a finite prefix gives convex order. If every moment difference vanishes, binomial inversion gives equality of the laws before and after every extension.

## A variance increase that can never give convex order

Compare length 22 modulo 42 with length 23 modulo $966=23\cdot42$. Counting all shifts in the two periods gives these nonzero bins.

| Number of units | 4 | 5 | 6 | 7 | 8 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| Length 22 modulo 42 | 0 | 4 | 24 | 12 | 2 |
| Length 23 modulo 966 | 10 | 138 | 429 | 344 | 45 |

In units of $1/966$, the binomial-moment differences from degree 2 through 8 are $75,364,705,680,325,60,-1$. All higher moments vanish. The variance increases by $150/966$ and the empty-window probability eventually increases along every admissible sequence with divergent reciprocal sum. Yet the expected payoff $(K-7)_+$ is strictly **smaller** after every finite common extension $T$. It counts precisely the event $K=8$ here, and its probability difference is
$
-\frac{1}{966}\prod_{q\in T}(1-8/q).
$
The strictly positive second moment difference also persists at every finite stage. Thus neither experiment can dominate the other in convex order after any finite common extension. This gives separate outcomes for the empty bin and the full set of convex payoffs within the interval prime-insertion model itself.

## Five primes cannot reverse the sparse deficit

Use length 10 modulo 21 for experiment 1 and length 11 modulo 231 for experiment 2. For $R=\prod_{q\in T}q$ let $S(T)$ be 231 times $R$ times the difference of empty-window probabilities. Equivalently $S(T)$ is the number of empty starts in the second period minus eleven times the number in the first. Direct counts in the two original periods give the following moment differences.

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $d_j=231\Delta M_j$ | 0 | 0 | 18 | 94 | 199 | 216 | 124 | 34 | 3 |

All higher entries vanish. The empty-bin formula gives $S(T)=\sum_j(-1)^j d_j\prod_{q\in T}(q-j)$. For $m=0,\ldots,6$ the coefficients $c_m=\sum_j(-1)^j d_j(-j)^m$ are $0,0,0,0,-24,2400,-55560$. In an extension by $n$ primes the coefficient $c_m$ multiplies the elementary symmetric polynomial of degree $n-m$ in the primes, for $0\le m\le n$. The first six extensions have the following exact formulas.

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

Direct gcd classification over $1\le N\le60$ and $p\in\{3,5,7,11,13,17,19,23\}$ with $p\nmid N$ gives 423 pairs. In 105 the laws agree. In 316 more the longer window already dominates. The pair $(N,p)=(21,11)$ is the only one that can acquire dominance but lacks it initially. The pair $(42,23)$ is the only one for which dominance is impossible. These counts refer to this finite range.

Run **python3 -I check_eventual_empty.py** from this directory. The [exact-integer verifier](check_eventual_empty.py) compares the moment formula against direct gcd enumeration for 672 full histograms over all shapes in four sites. For the sparse example it computes the initial full periods directly, then checks every bin at all six stages by both moment inversion and the one-prime histogram recurrence.
