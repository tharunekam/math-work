# Independent derivation of the Euclidean remainders

**Verdict.** The [reviewed proof](../mccranie-residual-review-20261203/smallest-large-euclidean-chain.md) establishes all three divisions and the exclusion $\ell\le2s^2$ for the specified prime order and branch. Its SHA-256 is 1841e8c96be8e7f8359b6d1c9df098a1b4c7a3665d799e5914c90d046dfa8e0d. Its [companion checker](../mccranie-residual-review-20261203/check_smallest_euclidean.py) has SHA-256 ca2d643b28b159d0b2a816a8723354e552e144b643567481aada947ed2213d02. The derivation below uses the same established premises and a different estimate on each side of $E$. There is no contradiction for unbounded $\ell$ in these results.

Assume $k\ge3$ is odd and $n=q^9p^4r^2$ solves $k\sigma(n)=(k+1)n+k-1$ with primes $q<p<r$ and $r>q^2$. Put $N=k+1$, $h=q-N$, $A=N(q-1)=hp-\ell$, $B=kq=h(p-1)-\ell$, $d=A(p-1)-\ell r$, and $E=h^2-(p+2)\ell d$. The preceding reduction gives $q\ge1024$, $0<g<r$ and positive odd $\ell,d$. The large-branch bounds give $r>(99/100)dp^4/B$, $B/p^2<1/2$ and $\ell d<V+1/20$, where $V=AB(p-1)/p^4$. The lower cutoff on $q$ uses the earlier bounded exclusion. [Size reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md) · [First rounding estimate](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/smallest-large-coupled-remainders.md)

Since $V<hB/p^2<h/2$ and $d\ge1$, one has $0<\ell/h<11/20$, even for $h=1$. The identity $h(p+q-1)=q(q-1)+\ell$ therefore gives $h(p+q-2)<q(q-1)$. By $p\ge q+2$ this gives $2h<q-1$. The defining equations $G=Ap^4-[\ell(p^3+p^2+p+1)+h]r$ and $d=A(p-1)-\ell r$ imply

$$
Ep(p-1)=\ell d(3p+1)+dh+\ell[h(2p-1)-\ell-G].
$$

Direct polynomial expansion in the free symbols $p,h,\ell,r$ yields this equality. [Independent symbolic check](identity-check.py)

For the sign, $G=BF/r^2+g(r-1)/r^2<BF/r^2+1$, where $F=1+\cdots+p^4$. The lower bound on $r$ gives

$$
G < (100/99)^2(F/p^4)(B/p^2)^2 B+1 < B .
$$

Indeed $F/p^4<2$, $B/p^2<1/2$, $d\ge1$, and $(100/99)^2/2+1/3<1$ with $B>3$. As $B=h(p-1)-\ell$, the bracket in the exact identity exceeds $hp>0$. This proves $E>0$ throughout the specified branch.

For an upper bound, $A<hp$ and $B<hp$ give $\ell d<h^2/p+1/20<p/4+1/20$. Also $h(2p-1)<p(p-1)$ by $2h<q-1<p-1$. Dividing the identity by $p(p-1)$ and discarding its two negative terms yields

$$
E < \ell+\frac{(p/4+1/20)(7p/2+1)}{p(p-1)}<\ell+1 .
$$

Here $h/\ell<p/2$ since $\ell\ge1$. Forty times the numerator of the last slack is $5p^2-57p-2>0$ for $p\ge1024$. As $h,p,\ell,d$ are odd, $E$ is even. The integer $\ell$ is odd, so $0<E<\ell$.

For $s=\gcd(k,q-1)$, the equations for $h,A,\ell,d$ give $s\mid h,A,\ell,d$. Hence $s^2\mid E$. Since $s$ is odd, $2s^2\mid E$, and positivity implies $\ell>2s^2$. In $h^2=(p+2)\ell d+E$ the positive remainder is below both $\ell$ and $p+2$ because $\ell<h<q<p$. Division by those two integers gives $(p+2)d=\lfloor h^2/\ell\rfloor$ and $\ell d=\lfloor h^2/(p+2)\rfloor$, respectively. Since $hp=A+\ell$ with $0<\ell<h$, the canonical residue of $-A$ modulo $h$ is exactly $\ell$.

In the source’s own sign estimate, $\ell<h$ and $d<p/3$ give $\ell r>h(p-1)^2-p/3>(9/10)hp^2$. Dividing the final comparison by $hp^2$ bounds the loss by $2/p+1/(3p)$. This gives $G<(125/81)(\ell/h)^2hp+1<hp$, which suffices for the sign in (1). For the source’s upper bound $(p/4+1/20)/(p-1)$ decreases in $p$ and is below $251/1000$ at $1024$. The two excesses above $\ell$ are then below $754/1000+251/2000+1/2000$ for $\ell=1$, or $754/1000+251/6000+251/2000$ for $\ell\ge3$. Both are below one, and there is no omitted even $\ell$. The source’s stronger gcd equality follows from $\gcd(h,A)=\gcd(h,B)=\gcd(h,k)$ since $0<h<q$ and $q$ is prime, and $\gcd(h,k)=\gcd(q-1,k)$. Finally $A=h(p-1)+(h-\ell)$ gives the floor statement for $p$ directly. Thus fixed $k,q$ determine the only candidate for each of $p,\ell,d,r$ in sequence. Integrality, primality, order, and the original Euler equality still constrain that candidate.
