# Excluding the two-smallest-prime gap $(p-q)^2\le q$ in the smallest Euler order

Let $n=q^9p^4r^2$ with primes $q<p<r$ and let $k\ge3$ be odd. Assume $k\sigma(n)=(k+1)n+k-1$. Then

$$ (p-q)^2>q. $$

This excludes a region in which the pair remainder $\ell$ could grow with $q$. It covers both size branches for $r$. The proof uses the earlier bounded exclusion giving $q\ge1024$, and it needs no further enumeration. The remaining wider gaps and McCranie’s conjecture stay open. [Earlier size alternatives](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md)

Put $s=p-q$, $N=k+1$, $h=q-N$, $A=N(q-1)$, $B=kq$ and $\ell=hp-A=pq-N(p+q-1)$. Suppose $s^2\le q$. Since $q\ge1024$, we get $1<p/q\le1+1/\sqrt q\le33/32$. In the small-$r$ branch the previous reduction gives $p^5>q^6/3$. This would imply $q<3(33/32)^5<4$, a contradiction.

In the large-$r$ branch $r>q^2$, the remainder bounds give $0<\ell<h$ and $0<R=d-Br/p^4<1/100$, where $d=A(p-1)-\ell r$ is a positive integer. Write $T=2q+s-1$, $J=T+2-4N$. Direct expansion gives $4\ell=TJ-s^2+1$ and $4h=2q-s-1+J$. Since $s\ge2$, the inequalities $0<\ell<h$ imply

$$0<J<1+\frac{s(s-2)}{2q+s-2}<2.$$

Consequently $J=1$, $N=(p+q)/4<p/2$, and $\ell=(2q+s-s^2)/4>q/4$. Positivity of $d$ now gives $r<N(q-1)(p-1)/\ell<4Np<2p^2$. Therefore

$$0<d=kqr/p^4+R<q/p+1/100<101/100.$$

This forces $d=1$ and $r=(1-R)p^4/(kq)$. [Euclidean-chain prerequisites](https://github.com/tharunekam/math-work/blob/125bb2765471b05053d04db3cd18065f3c9a8e88/research/math-fleet/workers/w07/runs/w07-20261203-euclidean-finiteness-a1/mccranie-residual-review-20261203/smallest-large-euclidean-chain.md) · [Bound on $R$](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/smallest-large-coupled-remainders.md)

Put $F=1+p+\cdots+p^4$ and $S=1+q+\cdots+q^9$. The Euler defect $g=B F(r^2+r+1)-A p^4r^2$ is a positive odd integer since $B,F,r$ are odd and $A$ is even. The identities $gq^9=kF(r^2+r+1)+(k-1)(q-1)$ and $gS=Np^4r^2+(k-1)q$ give

$$ kp^4r^2<gq^9<Np^4r^2. $$

For the upper bound use $g(S-q^9)\ge q^2>(k-1)q$. Substituting $r$ at $d=1$ yields

$$
\frac{p^{12}(1-R)^2}{kq^{11}}<g<
\left(1+\frac1k\right)\frac qk\left(\frac pq\right)^{12}.
$$

The lower bound exceeds $2(99/100)^2>1$, since $k<p/2$ and $p>q$. For the upper bound $k=N-1\ge q/2-1$ gives $k\ge511$ and $q/k\le1024/511$. It follows that

$$g<\frac{512}{511}\,\frac{1024}{511}\left(\frac{33}{32}\right)^{12}
=\frac{1667889514952984961}{574211151512993792}<3.$$

No odd integer lies between one and three. This concludes the exclusion.

## What the Euclidean divisions permit a descent to change

In the large-$r$ branch, keeping any two of $k,p,q$ fixed forces the third and ultimately $r$. For fixed $k,q$, the strict inequalities $0<\ell<q-N$ give $p=1+\lfloor N(q-1)/(q-N)\rfloor$. For fixed $k,p$, use $0<\ell<q-N<p-N$ to get $q=1+\lfloor N(p-1)/(p-N)\rfloor$. For fixed $p,q$, $pq=N(p+q-1)+\ell$ with $0<\ell<p+q-1$ gives $N=\lfloor pq/(p+q-1)\rfloor$. Once these three inputs are fixed, $\ell$ is fixed. The Euclidean chain fixes $d$ and $\ell r=A(p-1)-d$ fixes $r$. Thus a descent to a distinct admissible large-$r$ solution must alter at least two of $k,p,q$. It cannot simply replace the remainder with its smaller positive Euclidean remainder while holding two of those inputs fixed. A simultaneous transformation that preserves the prime and Euler conditions remains unproved.
