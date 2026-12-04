# Singular roots are impossible in the smallest Euler order

**Theorem.** Let $k\ge3$ be odd and $q<p<r$ primes. If $n=q^9p^4r^2$ satisfies $k\sigma(n)=(k+1)n+k-1$, then $q\nmid 2r+1$. This holds for every pair remainder $\ell$ and both size alternatives for $r$. It leaves the simple-root case open.

Write $N=k+1$, $h=q-N$, $A=N(q-1)$, $B=kq$, $\ell=hp-A$, and $d=A(p-1)-\ell r$. The earlier reduction gives $k<q$, $q\ge1024$, and positive odd integers $\ell,d$. Every solution satisfies either $r>q^2$ or $r^2<3q^2p$. In the latter case $p^5>q^6/3$. The lower cutoff on $q$ uses the earlier bounded exclusion. [Size bounds and exhaustive alternatives](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md)

Modulo $q$, both $A(p-1)$ and $\ell$ reduce to $-N(p-1)$. Thus in both branches

$$ \ell(r-1)+d\equiv0\pmod q. $$

**Large-$r$ alternative.** Here $2h<q-1$ and $\ell d<h^2/p+1/20$ by the Euclidean-chain result. Since $p\ge q+2$,

$$
\frac q4-\frac{h^2}{p}
>\frac{q(q+2)-(q-1)^2}{4(q+2)}
=\frac{4q-1}{4(q+2)}>\frac1{20}.
$$

Therefore $\ell,d\le\ell d<q/4$. If $q\mid2r+1$, the congruence above gives $q\mid2d-3\ell$. Since $\ell$ is odd, $2d-3\ell$ is odd and nonzero. It lies strictly between $-3q/4$ and $q/2$, which contains no nonzero multiple of $q$. [Euclidean-chain estimates](https://github.com/tharunekam/math-work/blob/125bb2765471b05053d04db3cd18065f3c9a8e88/research/math-fleet/workers/w07/runs/w07-20261203-euclidean-finiteness-a1/mccranie-residual-review-20261203/smallest-large-euclidean-chain.md)

**Small-$r$ alternative.** The positive integer $J=(r+1)d-\ell$ satisfies $dJ<B^2/p^3+1/4$. Multiplying its defining identity by $r-1$ and substituting $\ell(r-1)\equiv-d\bmod q$ gives

$$ (r-1)J\equiv r^2d\pmod q. $$

If $2r\equiv-1\bmod q$, multiplying by four gives $q\mid d+6J$. But $B<q^2$ and $p^5>q^6/3$ give

$$ dJ<3^{3/5}q^{2/5}+1/4<q/32+1/4. $$

The last step uses $3^3<2^5$ and $q^{3/5}\ge1024^{3/5}=64$. Since $d,J\ge1$, one obtains $0<d+6J\le7dJ<7q/32+7/4<q$. This contradicts the required divisibility. [Coupled-remainder identity and strict ceiling](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/smallest-coupled-remainders.md)

To interpret the conclusion, put $F=1+p+\cdots+p^4$. The Euler identity gives $kF(r^2+r+1)+(k-1)(q-1)=gq^9$ for the positive Euler defect $g$. Modulo $q$ this forces $q\nmid kF$, as otherwise $q\mid k-1$ despite $1<k<q$. The derivative of the resulting quadratic in $r$ is $kF(2r+1)$, so every root realized by a solution is simple modulo $q$. The argument imposes no upper bound on $\ell$ and does not exclude a simple root satisfying the full equation.
