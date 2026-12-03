# Independent audit of the fixed-$\ell$ limit

**Verdict.** The [reviewed note](../mccranie-residual-review-20261203/smallest-fixed-ell-finiteness.md) proves effective finiteness at each fixed positive $\ell$ in **both** size branches of the order $q<p<r$ with $n=q^9p^4r^2$ and odd $k\ge3$. Its SHA-256 is 05d972922131b83dbcd36890c167687a8ac72093d54fe1345dd321143de217a5. The [author’s check](../mccranie-residual-review-20261203/check_smallest_fixed_ell.py) has SHA-256 e956f4a259fada4229dfd8f3287a0fba41362144771e9ce756b65335293c831e. The argument includes an explicit bound depending on $\ell$. No search up to that bound or contradiction for unbounded $\ell$ follows.

## An independent qualitative proof for $r>q^2$

Assume the same smallest-prime order $n=q^9p^4r^2$, $q<p<r$, $r>q^2$ and odd $k\ge3$. Fix one positive integer $\ell$. For bounded $q$ the earlier bounds $k<q$, $p^5<12q^6$ and $pr<4q^4$ leave finitely many integer quadruples. Thus any infinite family at this fixed $\ell$ contains a sequence with $q\to\infty$.

Use $dp^4<q^2r$, $A>q^2/5$ and $T=A(p-1)=\ell r+d$. Then $d/r<q^2/p^4<1/p^2$ and $r>A(p-1)/(\ell+1)$. Combining with $pr<4q^4$ yields $p(p-1)<20(\ell+1)q^2$. In particular $p/q$ is bounded by a constant depending on $\ell$. Since $hp=A+\ell>q^2/5$ and $2h<q-1<p$, the ratios $h/p$ have a subsequence converging to $z$ with $0<z\le1/2$. Positivity of $z$ uses the bound on $p/q$ just obtained.

Along that subsequence $A/p^2=(hp-\ell)/p^2\to z$ and $B/p^2=(A-h)/p^2\to z$. The following limits preserve the same fixed $\ell$ and the same subsequence.

1. From $r=T/(\ell+d/r)$ one gets $r/p^3\to z/\ell$.
2. From $d=Br/p^4+R$ and $0<R<1/100$ one gets $d/p\to z^2/\ell$.
3. From $G=BF/r^2+g(r-1)/r^2$, $F/p^4\to1$ and $g/r<18q^{-2/5}\to0$, one gets $G\to\ell^2/z$. Since $G$ is integral, its finite limit is an integer and it is eventually constant on the subsequence. Hence $z$ is rational and positive.
4. Divide the exact identity in the [Euclidean-chain audit](euclidean-chain.md) by $p^2$. The limit of its right side is $3z^2+z^3/\ell+2\ell z$, and $1-1/p\to1$ on the left. Thus $E$ also converges and, being integral, is eventually constant on this subsequence.

If $E_0$ is the latter integer, then $z$ is a rational root of the monic polynomial $Z^3+3\ell Z^2+2\ell^2 Z-\ell E_0$. A rational root of a monic integral polynomial is an integer, contradicting $0<z\le1/2$. This proves qualitative finiteness at each fixed $\ell$, and for any fixed finite set of $\ell$ values by taking a finite union. The compactness argument by itself gives no numerical cutoff and leaves unbounded $\ell$ unresolved.

## Effective bound in the small-$r$ branch

Write $L=\ell$. If $r^2<3q^2p$, the earlier expansion bounds $d<Br/p^4+Bp/r^2+1/p^3$. Its first term is less than $q^4/p^3<q$, and its second is less than $q^2/p<q$. Thus $d<2q+1$. Since $q\ge1024$ and $p>q$, $p/30>1/5+2/q+1/q^2$. It follows that $Lr=A(p-1)-d>q^2p/6$, and squaring gives $L^2>q^2p/108>q^3/108$. This part uses no large-$r$ rounding claim.

## Explicit error bounds for $r>q^2$

In this paragraph use the manuscript’s finite-parameter notation $z=h/p$, $t=r/p^3$, $D=d/p$, $a=A/p^2$, $b=B/p^2$, $\epsilon=q^{-2/5}$. Its constants are

$$
M=300L^3,\quad U=125L[M(L+2)+L^2(L+21)],\quad
V=4(2L+3)+2L+1+L^2+LM,\quad W=LV+(3+6L+2L^2)U.
$$

From $(9/10)hp^2<Lr<hp^2$, $hp>q^2/5$ and $pr<4q^4$ one gets $p^2<(200/9)Lq^2<25Lq^2$, hence $1/(125L)<z<1/2$ and $(9/10)z<Lt<z$. Now $BF/r^2=b(F/p^4)/t^2<2L^2/z$, using $b<z$ and $(5/4)(10/9)^2<2$. Since $g/r<1$, this gives $1\le G<250L^3+1<M$. Also $0<E<L$. These are bounds uniform in $q$ for each fixed $L$.

For $x_0=L^2/G$, the exact formulas $Lt=a(1-1/p)-d/p^3$ and $a=z-L/p^2$, with $d<p$, first give $0<z-Lt<(L+2)/p$. Using $b=z-z/p-L/p^2$ and $F/p^4-1<2/p$ gives $|bF/p^4-z|<(L+3)/p$. The defect equation then gives $|Gt^2-z|<(L+3)/p+18\epsilon$ since $t<1$. By $z+Lt<1$, $G<M$ and $1/p<\epsilon$,

$$
|Gz^2-L^2z|
\le G|z-Lt|(z+Lt)+L^2|Gt^2-z|
<[M(L+2)+L^2(L+21)]\epsilon .
$$

Division by $Gz>1/(125L)$ gives $|z-x_0|<U\epsilon$. This step uses the positive lower bound on $z$.

The large-branch nearest-integer estimate divided by $p$ gives $|LD-ab(1-1/p)|<1/(20p)$. Since $0<a,b,z<1$, $|a-z|<L/p$ and $|b-z|<(L+1)/p$, it yields $|LD-z^2|<(2L+3)/p$ and $0<LD<z^2+1/(20p)<1$. Subtracting $3z^2+z^3/L+2Lz$ from $E$ in the exact normalized identity gives the signed difference

$$
(3+z/L)(LD-z^2)+(E+LD-Lz)/p-(L^2+LG)/p^2 .
$$

Its absolute value is below $V/p$ by $3+z/L<4$, $E+LD+Lz<2L+1$ and $G<M$. Thus at $P(X)=X^3+3LX^2+2L^2X-LE$ one has $|P(z)|<LV/p$.

If $q^2>(2M^3W)^5$, then $\epsilon<1/(2M^3W)$. Since $W\ge U$ and $z<1/2$, we have $0<x_0<1$. On $[0,1]$, $0<P'(x)\le3+6L+2L^2$. This leads to $|P(x_0)|<W\epsilon<1/(2M^3)$. But $G^3P(L^2/G)$ is an integer and cannot vanish, by the rational-root theorem and $0<x_0<1$. Hence $|P(x_0)|\ge1/G^3>1/M^3$. This contradiction proves $q^2\le(2M^3W)^5$, including its stated weak endpoint. The explicit argument involves no passage to a limit.

For each fixed $L$, both branches now bound $q$. The previous bounds $k<q$, $p<2q^2$ and $r<q^2p$ give a finite integer domain. Therefore along any sequence of distinct solutions in this pattern $L$ tends to infinity. A threshold independent of $L$ is still absent.
