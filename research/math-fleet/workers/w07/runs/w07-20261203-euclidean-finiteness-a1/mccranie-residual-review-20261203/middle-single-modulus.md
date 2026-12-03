# One variable modulus for the middle order

Let $k\ge3$ be odd, with $N=k+1$ and primes $p<q<r$. Consider a candidate from the [double quotient](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md) for $n=p^4q^9r^2$. Write $F=1+p+\cdots+p^4$, $S=1+q+\cdots+q^9$, $M=p^4r^2$, $A=N(q-1)$, $B=kq$, $P=BF$, $Q=Ap^4$, $L=Q-P$, $G=Q-Lr$ and $g=P(r^2+r+1)-Qr^2$. Use the necessary conditions $p>N$, $q\equiv1\pmod{12}$, $r>q^2$, $\ell=pq-N(p+q-1)\ge1$ and $\ell r=A(p-1)-d$ for $d>0$. **Retain the candidate only if $kM<gq^9<NM$.** This is a checkable necessary filter from the [near-diagonal proof](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/near-diagonal-exclusion.md). It is an explicit hypothesis of the equivalence below.

## The exact congruence

On those candidates the original equation holds if and only if

$$
kF(r^2+r+1)\equiv(k-1)(1-q)\pmod{q^9}.
$$

Indeed let $H=kFS(r^2+r+1)-Nq^9M-(k-1)$ and $K=kF(r^2+r+1)+(k-1)(q-1)$. Expanding gives $(q-1)H=gq^9-K$. Also $kM<K<NM$. For the upper bound,

$$
Np^4-kF=(p-N)(p^3+p^2+p+1)+1>p^3,\qquad kF<p^5 .
$$

Consequently $(Np^4-kF)r^2-kF(r+1)>p^3[r^2-p^2(r+1)]>(k-1)(q-1)$, since $r>q^2\ge(p+2)^2$. The lower bound follows from $F>p^4$. The retained filter now gives $|(q-1)H|<M$. Since $r<N(p-1)(q-1)/\ell<p^2(q-1)/\ell$,

$$
|H|<M/(q-1)<p^8(q-1)/\ell^2<q^9 .
$$

The stated congruence is $q^9\mid K$, equivalently $q^9\mid H$ since $\gcd(q-1,q)=1$. The displayed size bound forces $H=0$.

If $q\mid F$ the congruence already fails, because $q>k$. Otherwise it asks whether $(2r+1)^2\equiv-3+4(k-1)(1-q)/(kF)\pmod{q^9}$. For fixed $k,p,q$ at most one positive $r<p^2q/\ell$ can work. Two such roots would give $q^9\mid(r_1-r_2)(r_1+r_2+1)$, whose absolute value is below $q^3(2q^3+1)<q^9$. The unresolved step is to exclude the possibility that this unique small positive root exists and equals the prescribed second quotient.

## Why the direct descents stop

The [elimination identities](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-delta.md) give $Q=G(r^2+r+1)-gr$, $dL=AB+\ell G$ and
$A[(p-1)dG-\ell B]=G(d^2-\ell d+\ell^2)+\ell dg$. The companion root in $r$ is negative, since the root product is $(G-Q)/G<0$. In the last identity the companion in $\ell$ is $-dr$, since the root product is $d[d-A(p-1)]=-d\ell r$. The companion in $d$ is $\ell L/G=\ell(r+1-g/G)$. This exceeds $r(1-2/q)$ by $g/r<2/(\ell q)$ and $G\ge1$. In comparison $d/r=B/p^4+E/r<1/3$, where $E=(p-1)G/p^4<1/(3p)$ by the [largest-prime bound](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-largest-prime-gap.md), and $q<p^{5/4}<p^2$ by the defect-product bound. Thus even an integral companion in $d$ increases that coordinate. These sign checks concern the displayed single-coordinate Vieta moves.

For every quotient candidate, put $T=g+(k-1)q(q-1)$. The exact residual identity is $gq^{10}-AM-T=q(q-1)H$, obtained from $(q-1)H=gq^9-K$ and the definition of $g$. **For the rest of this paragraph assume $H=0$**, equivalently that a retained candidate satisfies the displayed congruence modulo $q^9$. Only under this additional assumption does the residual identity become the norm equation $g(q^5)^2-A(p^2r)^2=T$ used below. The filter and the bound on $r$ give $g<p^9/q^7<p^2$, hence $0<T<2q^3<q^5$. If $g/A=(a/b)^2$ in lowest terms, write $g=ca^2$, $A=cb^2$ with $c$ a positive integer. The norm then factors as $c(aq^5-bp^2r)(aq^5+bp^2r)\ge q^5$, a contradiction. For the resulting irrational $x=\sqrt{g/A}$, the specific reduced rational $p^2r/q^5$ fails the necessary convergent bound:

$$
q^{10}(x-p^2r/q^5)=\frac{T}{A(x+p^2r/q^5)}
>\frac{(k-1)\sqrt{q-1}}{2\sqrt{k+1}}>1 .
$$

The middle-order equation survives both tests as a possibility. No all-parameter contradiction or finite search bound follows here.
