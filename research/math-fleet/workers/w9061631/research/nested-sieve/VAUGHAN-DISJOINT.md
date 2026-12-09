# Many pairwise disjoint Egyptian triples with first denominator near n/5

Fix $0<\theta<1$. Write $L=\log X$, $Z=\exp(\eta L^\theta)$, $S=\lfloor Z^{1/16}\rfloor$, with a fixed positive η. For all but

$$
 O_\theta\!\big(X\exp[-c_\theta(\log X)^{\min(2\theta,1-\theta)}]\big)
$$

integers $2\le n\le X$, there are at least $c_\theta(\log n)^{2\theta}$ representations

$$
 5/n=1/x_i+1/y_i+1/z_i,\qquad x_i<y_i<z_i,
 \qquad 0<5x_i-n\le n\exp[-c'_\theta(\log n)^\theta].
$$

All $3H$ denominators in the indicated collection are pairwise different. At $\theta=1/3$ one obtains $\gg(\log n)^{2/3}$ disjoint representations with $O(X\exp[-c(\log X)^{2/3}])$ exceptions. This is an almost-all integer result. In particular, division by the prime number theorem converts the same exception bound to a relative $O(\log X\exp[-c(\log X)^{\min(2\theta,1-\theta)}])$ exceptional proportion among primes. It also applies among primes in each fixed reduced residue class, with constants depending on the modulus.

## The finite tilted sieve

Use the prime moduli $\sqrt Z<q\le Z$ and reduced slopes $r,s\le S$ from [the weighted distribution proof](VAUGHAN-WEIGHTED.md). Each admissible slope $5rs\mid q+1$ singles out the root $rn+s=0\pmod q$; distinct reduced slopes have distinct roots at the given modulus. Write $B_q$ for the root set and $w_q=|B_q|/q$. The divisor-weighted Bombieri–Vinogradov argument there gives $\sum_q w_q\gg(\log Z)^2$. Take an initial segment of these moduli whose sum $\lambda$ lies in $[a(\log Z)^2,a(\log Z)^2+1]$ with fixed sufficiently small $a>0$, possible since $0\le w_q\le1$. For an integer $n$, let $H(n)$ count the selected prime moduli with $n\bmod q\in B_q$.

Set $u=\min(1/2,\gamma L/((\lambda+1)\log Z))$ with a sufficiently small fixed $\gamma>0$, and $v=u\lambda$. Then $v\asymp\min((\log Z)^2,L/\log Z)$. Take an even $K\in[12v,12v+2]$. For each $n$, independently retain each hit with probability $u$. Even-order Bonferroni for the probability that no hit remains gives

$$
 (1-u)^{H(n)}\le\sum_{j=0}^K(-u)^j\binom{H(n)}j.
$$

For any fixed $j$-set $I$ of distinct moduli, CRT gives the number of joint hits in $[1,X]$ as $X\prod_{q\in I}w_q+O(\prod_{q\in I}|B_q|)$. The total absolute error through $K$ is at most $(K+1)Z^{2K}$, since fewer than $Z$ moduli and at most $Z$ roots per modulus occur. By choosing $\gamma$ small, this is at most $X^{1/2}$ for all large $X$. The main alternating truncation differs from $\prod_q(1-uw_q)$ by at most $\sum_{j>K}v^j/j!\le2(ev/(K+1))^{K+1}\le e^{-2v}$. The product is at most $e^{-v}$. Moreover, for $H(n)\le\lambda/4$ one has $(1-u)^{H(n)}\ge e^{-v/2}$. The number of these integers is consequently $O(Xe^{-v/2}+X^{1/2}e^{v/2})=O(Xe^{-c v})$, as $v=o(L)$. Every other integer has more than $\lambda/4\gg(\log X)^{2\theta}$ distinct hit moduli. Discard $n<\sqrt X$, another smaller exceptional set.

## Arithmetic separation

At each hit choose its unique reduced slope and write $t=(q+1)/(5rs)$, $k=(rn+s)/q$. These are positive integers. Set

$$
 x=stk,\qquad y=nrst=n(q+1)/5,\qquad z=nrtk.
$$

The identity $5rstk=rn+s+k$ gives the Egyptian fraction equality by clearing positive denominators. It further gives

$$
 d_q=5x-n=\frac n q+\left(1+\frac1q\right)\frac sr,
 \qquad
 \frac{5z}{n^2}=\left(\frac r s+\frac1n\right)\left(1+\frac1q\right).
$$

Thus $n/q<d_q\le n/q+2S$, and $d_q\le 2n/\sqrt Z$ for all large $X$. If $q<Q$ are distinct hit primes, then $n/q-n/Q\ge n/Z^2>2S$, so $d_q>d_Q$. Hence all first denominators differ. All middle denominators differ by the exact formula for $y$.

For the last denominators, write $a=r/s$. Two distinct rational slopes differ by at least $1/S^2$. For $q>\sqrt Z$,

$$
 a+1/n < 5z/n^2 \le a+1/n+(S+1)/\sqrt Z .
$$

Because $(S+1)/\sqrt Z<1/S^2$ for all sufficiently large $Z$, different slopes give disjoint intervals. Within one slope the factor $1+1/q$ strictly decreases as the modulus grows. Therefore all last denominators differ, including when the same reduced slope recurs at several primes. Finally $x\le n/3<n<y\le n(Z+1)/5<n^2/(5S)\le z$. The last strict inequality uses $n>S(Z+1)$, which follows from $n\ge\sqrt X$ at fixed $\theta<1$. These disjoint ranges prove the assertion about all $3H$ denominators.

The companion Lean file `VaughanMultiplicity.lean` states the integer offset interval and separation, the ordered parameter inequality and the cross-multiplied ordered triple. The distribution and the asymptotic multiplicity argument above use the external Bombieri–Vinogradov theorem.