# Disjoint blocks with matching valuations in every fixed prime band

Fix an integer length $k\ge1$ and a real cutoff $Y\ge 2$. Put $s=\pi(Y)$. There are two disjoint positive blocks of $k$ consecutive integers among the first
\[
                 Nk\quad\text{integers},\qquad N=2\binom{5s}{s}+1,
\]
whose complete LCM valuations are equal at every prime $p\le Y$. In particular for each fixed $C>1$ and $Y=Ck$ the later start is at most $k\exp(O_C(k/\log k))$ as $k\to\infty$. The valuations here include every exponent even if its prime power exceeds $Y$. The assertion compares only primes up to $Y$: equality of the full LCMs does not follow.

Partition $[1,Nk]$ into its $N$ disjoint blocks $I_j=(jk,(j+1)k]$, $0\le j<N$. For each $p\le Y$ set $b_p=\max\{e:p^e\le k\}$, allowing zero. Every block contains a multiple of $p^{b_p}$. The valuation $v_p(M(I_j))$ exceeds the baseline $b_p$ by $a_{p,j}\ge0$. At level $p^{b_p+t}$ with $t\ge1$, at most $\lfloor Nk/p^{b_p+t}\rfloor$ distinct blocks contain a multiple. Therefore
\[
 \sum_j a_{p,j}\le \sum_{t\ge1}\frac{Nk}{p^{b_p+t}}
      = \frac{Nk}{p^{b_p}(p-1)} < N\frac p{p-1}\le2N .
\]
After summing over the $s$ primes, more than half the blocks have $\sum_p a_{p,j}\le4s$. The number of nonnegative integer vectors of length $s$ with sum at most $4s$ is $\binom{5s}{s}$, by adding one slack coordinate. There are more such blocks than vectors. The two blocks with the same vector have identical full local valuations for every prime in the band. Finally $\binom{5s}{s}\le2^{5s}$, and the prime number theorem gives $s=O_C(k/\log k)$.

## The same phenomenon in a window starting anywhere

For every integer $X\ge0$, the window $(X,X+N'k]$ contains two such disjoint blocks when
\[
                 N'=2\left(\binom{9s}{s}+s+1\right).
\]
Tile the window into $N'$ blocks. For each $p\le Y$, exclude the block, if any, containing a multiple of the smallest power $p^{r_p}>N'k$. There is at most one such block per prime. On all remaining blocks no higher power of that prime can occur. For a level $q=p^{b_p+t}\le N'k$, the number of multiples in the window is at most $N'k/q+1\le2N'k/q$. The total truncated excess, summed over all blocks and all primes, is thus less than $4N's$. More than $N'/2$ blocks have truncated excess at most $8s$. Removing the at most $s$ excluded blocks leaves more than $\binom{9s}{s}$ blocks, and stars and bars finishes the proof. This bound on the window length is independent of $X$.

## Exact examples

The following pairs have disjoint blocks, equal LCM valuations at every $p\le Y$, and different full LCMs. Write $D=P/M$, the product divided by the LCM. In each example $D_m/D_n>1$, just as required for a potential equal-LCM pair. The exact product ratios do not equal those defect ratios. The checker recomputes the local valuations, both defects and both full LCMs from the entries.

| $k$ | $Y$ | earlier start $n$ | later start $m$ | $D_m/D_n$ |
|---:|---:|---:|---:|---:|
| 5 | 20 | 225 | 280 | 3/2 |
| 9 | 27 | 765 | 1278 | 5/2 |
| 12 | 36 | 624 | 1248 | 21 |
| 20 | 60 | 2280 | 4580 | 18 |

These examples and the counting argument identify a limitation of fixed-band valuation tests. They do not bound the largest prime needed to distinguish two blocks in general.
