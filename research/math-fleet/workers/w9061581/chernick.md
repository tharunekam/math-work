# The three-factor Chernick family cannot refute A226014

Suppose $k$ is a positive integer and $6k+1,12k+1,18k+1$ are prime. Their product $n$ fails both alternatives of the registered A226014 criterion. This result uses the published exhaustive classification of the indicated small Mordell curves.

Let $d$ be the order of 2 modulo $n$ and let $c$ be the first return in the A226014 statement. The [odd-residue description](balanced_semiprimes.md) gives $c<d$: the orbit includes the even representative 2. The Chinese remainder theorem and Fermat's theorem give $d\mid\mathrm{lcm}(6k,12k,18k)=36k$. Thus $c<36k$.

Write $n-1=36kI$ with $I=36k^2+11k+1$. In particular $n+1$ is 2 modulo 4 and is larger than 2, excluding the Mersenne alternative. Suppose instead that $n-1=c2^x$ for some positive $x$. Then the odd part of $n-1$ divides $c$. For even $k$, the index $I$ is odd and $I>36k$, a contradiction. For odd $k$, the odd part of $n-1$ is $9k$ times the odd part of $I$. Because $c<36k$, the odd part of $I$ must be 1 or 3. Consequently $I=m2^t$ with $m\in\{1,3\}$ and $t\ge0$.

Completing the square gives
$$
(72k+11)^2+23=144m\,2^t=9m\,2^{t+4}.
$$
Write $t+4=3q+j$ with $j\in\{0,1,2\}$. For $m=1$ take $(s,b)=(9,9)$, and for $m=3$ take $(s,b)=(1,3)$, so that $s^2(9m)=b^3$. Set
$$
 X=b\,2^{q+j},\qquad Y=s\,2^j(72k+11),\qquad K=-23s^2 4^j.
$$
These are integers and $Y^2=X^3+K$. The six possible values of $K$ are $-23,-92,-368,-1863,-7452,-29808$.

Bennett and Ghadermarzi classified the integral solutions for $0<|K|\le10^7$. Their Section 5.3, Table 5 lists every $K$ in this range for which a solution has $\sqrt{X}/|K|>1$. Each of the six values above is absent. It follows that $2^q\le X\le K^2<2^{30}$, so $q\le29$ and $t\le85$. This is an application of their finite classification. It does not require Hall's conjecture. [Bennett and Ghadermarzi, *Mordell's equation: a classical approach*, §5.3 and Table 5](https://doi.org/10.1112/S1461157015000182)

The accompanying exhaustive integer check finds exactly three square discriminants $144m\,2^t-23$ for these two multipliers and $0\le t\le85$.

| $m$ | $t$ | Square root | Result for $k$ |
| ---: | ---: | ---: | --- |
| 1 | 0 | 11 | 0 |
| 3 | 1 | 29 | $1/4$ |
| 3 | 4 | 83 | 1 |

Only $k=1$ is a positive integer. Here $n=1729$, and iterating the registered map gives $c=18$. The quotient $(n-1)/c=96$ has odd factor 3. This eliminates the last case.

The companion script checks the square discriminants, the scaling identities for the six Mordell curves, and the return length at 1729. Its numerical assertions use integer arithmetic. The completeness of the Mordell-point bound is supplied by the cited paper. The original conjecture also concerns composites outside this family.
