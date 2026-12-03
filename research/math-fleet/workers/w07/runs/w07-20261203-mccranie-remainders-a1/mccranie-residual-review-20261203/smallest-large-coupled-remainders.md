# Two integer products in the branch $r>q^2$

Use the notation and hypotheses of the [smallest-order $(9,4,2)$ reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md). In particular $q<p<r$, $q\ge1024$, $r>q^2$, $p^5<12q^6$, $pr<4q^4$, and $\ell r=A(p-1)-d$, where $\ell,d$ are positive odd integers. Write $S=\sigma(q^9)$. For each $k,q,p$ the following two values are forced before any computation of $r$:

1. $\ell d$ is the nearest integer to $V=AB(p-1)/p^4$, with $|\ell d-V|<1/20$.
2. $g\ell^2$ is the largest integer strictly below $X=Np^4A^2(p-1)^2/S$ in a prescribed residue class modulo 8. The residue class $c$ is determined by $5c(q+1)/2\equiv w+(w-1)q\pmod8$, where $w=N/2$.

In particular the first integer must be congruent to $\ell A(p-1)$ modulo $\ell^2$, and the second must be divisible by $\ell^2$. Both products apply to the branch complementary to the [$dJ$ ceiling](smallest-coupled-remainders.md). They give necessary arithmetic tests in three variables.

## Proof of the nearest-integer assertion

Write $R=d-Br/p^4=Bp/r^2+\epsilon$, where $0<\epsilon<g/(p^3r)$. The original reduction gives $R<q^2p/r^2+pr/q^8<p/q^2+4/q^4$. In this branch $p<2q^{6/5}$, hence $R<1/100$ for $q\ge1024$. Consequently $r>(99/100)dp^4/B$. Multiplying $d=Br/p^4+R$ by $\ell$ gives

$$
\ell d-V=-Bd/p^4+\ell R .
$$

The first term has magnitude $Bd/p^4=B^2r/p^8+BR/p^4<4q^8/p^9+1/(100q^2)<5/q$. For the second, $\ell<Ap/r$ and $r>(99/100)dp^4/B$ imply

$$
\frac{\ell Bp}{r^2}
<\left(\frac{100}{99}\right)^3\frac{A}{B}
       \left(\frac{B}{p^2}\right)^5\frac1{d^3}
<\left(\frac{100}{99}\right)^3\frac{4}{3\cdot32}.
$$

Here $A/B=(1+1/k)(1-1/q)<4/3$, and the proper divisors $n/p,n/q$ imply $k<pq/(p+q)$, so $B/p^2<q^2/[p(p+q)]<1/2$. Also $\ell<Ap/r<p$ and $g<r$ show $\ell\epsilon<1/p^2$. Thus $-5/q<\ell d-V<(100/99)^3/24+1/p^2<1/20$ as claimed.

## Proof of the residue-class assertion

We first sharpen $d p^4<q^2r$. Since $p<2q^{6/5}\le q^{3/2}/4$ for $q\ge1024$,

$$
R<2p/q^2<q/(2p)<q/(p+q)<1-k/q.
$$

As $d\ge1$, this gives $Br/p^4=d-R>d(k/q)$, which is the desired bound.

Writing $T=A(p-1)=\ell r+d$ in the Euler identity $gS=Np^4r^2+(k-1)q$ yields

$$
S(X-g\ell^2)=Np^4d(2T-d)-(k-1)q\ell^2 .
$$

This is positive: $d(2T-d)>\ell r$, $N>k-1$, $\ell<p$ and $p^4r>q\ell$. Dropping the subtracted term and using $dp^4<q^2r$, $N<q$, $A<q^2$ and $S>q^9$, gives

$$
0<X-g\ell^2<\frac{2NA p q^2r}{S}<\frac{2pr}{q^4}<8 .
$$

Finally $(q+1)gH/2=w(p^2r)^2+(w-1)q$, where $H=q^8+q^6+q^4+q^2+1\equiv5\pmod8$. Since $(p^2r)^2\equiv1\pmod8$ and $(q+1)/2$ is odd, the stated congruence determines $g\pmod8$. Also $\ell^2\equiv1\pmod8$. The strict interval of length eight between $X-8$ and $X$ therefore determines $g\ell^2$ uniquely.

No conflict between the two forced integers and the exact Euler equality has been established for all $k,q,p$.
