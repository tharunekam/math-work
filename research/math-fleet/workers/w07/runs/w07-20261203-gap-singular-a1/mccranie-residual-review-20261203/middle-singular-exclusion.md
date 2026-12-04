# Excluding singular quadratic roots in the middle order

**Theorem.** Suppose $k\ge3$ is odd, $p<q<r$ are primes, $n=p^4q^9r^2$, and $k\sigma(n)=(k+1)n+k-1$. Then $q\nmid 2r+1$. In particular, any solution of the [one-modulus test](https://github.com/tharunekam/math-work/blob/125bb2765471b05053d04db3cd18065f3c9a8e88/research/math-fleet/workers/w07/runs/w07-20261203-euclidean-finiteness-a1/mccranie-residual-review-20261203/middle-single-modulus.md) must use a simple root modulo $q$. Existence of such a solution remains open.

Write $N=k+1$, $u=p-N$, $s=\ell=pq-N(p+q-1)$, $A=N(q-1)$, $B=kq$, $F=1+p+\cdots+p^4$. The [quotient reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md), [defect-product bound](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-delta.md), and [largest-prime bound](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-largest-prime-gap.md) give $q\equiv1\pmod{12}$, $q\ge13$, $0<s<u$, $r>q^2$, $q<p^{5/4}$, and positive odd integers $d,G,g$ satisfying

$$
sr=A(p-1)-d,\qquad d=Br/p^4+E,\quad 0<E<1/(3p),
$$
$$
G=BF/r^2+\theta,\quad 0<\theta<2/(s q),\qquad gq^9<Np^4r^2 .
$$

Since $N=(pq-s)/(p+q-1)$, we have $2N>p$; subtracting $p$ gives numerator $p(q-p+1)-2s>0$. Thus $s<u<p/2$. Further, $N(p-1)=u q-s$, so $s(r-1)+d=q[u(q-1)-s]$. If $q\mid2r+1$, it follows that
$$
t=(2d-3s)/q
$$
is an odd integer. We exclude both signs.

## Negative $t$

Here $t>-3/2$, so $t=-1$, $s=(q+2d)/3>q/3$ and $r<3Np$. Put $x=q/p$, $v=N/p$, $\lambda=k/p=v-1/p$. Then $1<x<3/2$, $v<x/(1+x-1/p)$, and $d<3\lambda v x+1/(3p)$. For $p\ge100$ we have $v<0.603$, so $d<3$ and hence $d=1$. If $x\le11/10$ then $v<0.527$ and the same inequality gives $d<1$. If $x>11/10$, then $r<p^4/(kq)$ from $d=1$. Since $\lambda>0.49$ and $N/k<50/49$,
$$
g<\frac{Np^{12}}{k^2 q^{11}}
<\frac{50}{49}\frac{100}{49}\left(\frac{10}{11}\right)^{11}<1 .
$$
This leaves $p<100$ for the finite check.

## Positive $t$

The estimates below apply for $p\ge100$. Define
$$
\eta=\frac{s r}{N p q},\qquad f=F/p^4,\qquad
J=2s-tG,\qquad \lambda_0=\frac{tG}{2s}=1-\frac{J}{2s}.
$$
We have $1-3/p<\eta<1$ and $1<f<1+2/p$. For the lower bound use
$$
\eta\left(1+\frac{B}{s p^4}\right)
=(1-1/p)(1-1/q)-\frac{E}{N p q}.
$$
Both $B/(s p^4)<p^{-7/4}$ and $E/(Np q)$ are below $1/(4p)$. The exact formula for $d$ gives
$$
s t=2\lambda v x\eta+s(2E-3s)/q<2x .
$$
In particular $s<2x$ and $t<2x/s$. The last strict bound on $s$ also holds for $5\le p<100$, by $\eta<1$ and $2E<3s$.

The formula for $G$ gives
$$
G=\frac{\lambda}{v^2}\frac{s^2}{x}\frac f{\eta^2}+\theta
<2.2\, s^2/x .
$$
Indeed $\lambda/v^2<2$ and $2(1+2/100)/(1-3/100)^2+2/100<2.2$. Set $D_0=Br/p^4=d-E$. Multiplying the exact expressions for $d$ and $G$ yields
$$
\lambda_0=\lambda\frac{k}{N}\frac f\eta-\frac{3G}{2q}
             +\frac{D_0\theta+EG}{s q}.
$$
It follows that $|\lambda-\lambda_0|<21/p$. The first term differs from $\lambda$ by less than $5.2/p$, since $1-2/p<k/N<1$ and $(1+2/p)/(1-3/p)<1+5.2/p$. Next $G/q<8.8/p$. Finally
$$
\frac{D_0\theta}{s q}<\frac{t+3s/q}{s^2 q}<2.03/p,\qquad
\frac{EG}{s q}<0.03/p.
$$

We also have the uniform estimate $|tJ-4\lambda^3|<133 x/p$. To see this, use $x(1-\lambda)=v+(x-v)/p+s/p^2$, which follows from $u q=N(p-1)+s$. Consequently
$$
2s t(1-\lambda)
=4\lambda v\big[v+(x-v)/p+s/p^2\big]\eta
 +2s(2E-3s)(1-\lambda)/q .
$$
In subtracting $4\lambda^3$, the contribution from $v^2\eta-\lambda^2$ has absolute value below $20/p$ after multiplication by $4\lambda$. This follows from $|v-\lambda|=1/p$ and $1-\eta<3/p$. The contribution from $(x-v)/p+s/p^2$ is below $4.08x/p$, and the final term has absolute value below $6s^2/q<24x/p$. Replacing $\lambda$ by $\lambda_0$ in $2st(1-\lambda)$ changes the result by less than $84x/p$. This proves the estimate, since $tJ=2st(1-\lambda_0)$.

For $p\ge100000$, $x/p<p^{-3/4}<1/5600$ and $0.49<\lambda<1$. Hence $0<tJ<5$. As $J$ and $t$ are odd, $tJ=1$ or $3$. In particular $0<\lambda_0<1$, and the preceding estimates give
$$
\left|tJ-4\left(1-\frac{J}{2s}\right)^3\right|
<133/5600+252/100000<0.03 .
$$
For $(t,J)=(1,1)$ the cubic is $1/2$ at $s=1$ and at least $4(5/6)^3$ for odd $s\ge3$. For $(t,J)=(3,1)$ its values at $s=5,7$ are $4(9/10)^3$ and $4(13/14)^3$. For $(t,J)=(1,3)$ its values at $s=15,17$ are $4(9/10)^3$ and $4(31/34)^3$. In each of the last two pairs the lower value is below $2.97$ and the upper exceeds $3.03$. Monotonicity in positive $s$ excludes all odd $s$.

## Finite check

For $5\le p<100000$ the identity $u(q+p-1)=p(p-1)+s$ with $0<s<u$ determines both $q$ and $s$ by one division for each odd $0<u<p/2$. Here $q<18p$, since $q<p^{5/4}$. For $p\ge100$ the preceding negative case is already excluded, and $s<2q/p<36$ is necessary. In both signs the [one-modulus congruence](https://github.com/tharunekam/math-work/blob/125bb2765471b05053d04db3cd18065f3c9a8e88/research/math-fleet/workers/w07/runs/w07-20261203-euclidean-finiteness-a1/mccranie-residual-review-20261203/middle-single-modulus.md) requires
$$
kF(2r+1)^2+3kF+4(k-1)(q-1)\equiv0\pmod{q^9}.
$$
Thus a singular root requires $q^2\mid 3kF+4(k-1)(q-1)$. The integer checker runs over the 9,590 primes in the stated $p$ range and retains 2,823 ordered pairs after the quotient, order, prime, congruence and size restrictions. None satisfies that necessary divisibility. This completes the singular case. [Standalone Python checker](verify_middle_singular.py) · [Executed output](verify_middle_singular.log)
