# Independent audit of the two forced integers for $q<p<r$ and $r>q^2$

**Verdict.** Both rounding rules hold for every odd $k\ge3$ and solution $n=q^9p^4r^2$ with primes $q<p<r$ and $r>q^2$. The first determines $\ell d$ by distance to an explicit rational number. The second determines $g\ell^2$ by a strict upper bound and one residue modulo 8. These are necessary tests. The proof leaves the compatibility of the two integers and the remaining Euler equation open. [Reviewed manuscript](../mccranie-residual-review-20261203/smallest-large-coupled-remainders.md)

| Input | SHA-256 |
| --- | --- |
| Smallest large coupled remainders | 2fb317b048ffb9df433c8702d9c8d28b5a617efa5baac1f5f0b3079f599bfca9 |
| Smallest four-two remainder | ea253df15c6c6ccb30d8059e75d59c53645e40c25bcd10928ef88a61cf92ca61 |
| Smallest coupled remainders | fd4a735858a456be49391d1e314f5ceba942050cb3d752443ad4fa0c0196961c |

Use $N=k+1$, $A=N(q-1)$, $B=kq$, $S=1+q+\cdots+q^9$ and $T=A(p-1)=\ell r+d$. The earlier reduction supplies $q\ge1024$, $p^5<12q^6$, $pr<4q^4$, $q\equiv1\bmod12$, $0<g<r$, and positive odd $\ell,d$. The lower bound on $q$ includes the earlier bounded exclusion. I did not repeat that search. [Earlier size bounds](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md) · [Previous independent audit of the defect expansion](../mccranie-smallest-coupled-independent/review.md)

## The nearest integer to $V=BT/p^4$

Put $R=d-Br/p^4=Bp/r^2+\epsilon$. The exact upper and lower bounds for $\epsilon$ follow from its numerator $g(p-1)(r-1)-B$ over $p^4r^2$, since $g\ge1$, $p,r>q$ and $B<q^2$. In particular $0<\epsilon<g/(p^3r)$. The earlier estimate $R<q^2p/r^2+pr/q^8$ gives $R<p/q^2+4/q^4$ in this branch. Since $p<2q^{6/5}$ and $q\ge1024$, its upper bound is at most $2/256+4/1024^4<1/100$. Hence $r>(99/100)dp^4/B$, using $d\ge1$.

Multiplication by $\ell$ and substitution for $\ell r$ give $\ell d-V=-Bd/p^4+\ell R$. The magnitude of the negative part is $B^2r/p^8+BR/p^4<4q^8/p^9+1/(100q^2)<5/q$. For the positive part, $\ell<Ap/r$ gives

$$
\ell Bp/r^2<ABp^2/r^3<(100/99)^3 (A/B)(B/p^2)^5/d^3 .
$$

Here $A/B<4/3$, and the proper-divisor inequality $k<pq/(p+q)$ gives $B/p^2<q^2/[p(p+q)]<1/2$. Further, $A<q^2<r$ yields $\ell<p$, so $\ell\epsilon<1/p^2$ by $g<r$. The full signed error lies strictly between $-5/q$ and $(100/99)^3/24+1/p^2$. At $q=1024$ the lower bound already exceeds $-1/20$. Replacing $p$ by $1024$ in the upper bound leaves a margin $107699628683/15261483663360$ below $1/20$. Thus the nearest integer is unique. The equality $d=T-\ell r$ also gives $\ell d\equiv\ell T\bmod\ell^2$ directly.

## The integer immediately below $X=Np^4T^2/S$ in its residue class

Because $q^{3/10}\ge8$, one has $p<2q^{6/5}\le q^{3/2}/4$. The bounds for $R$ give

$$
R<2p/q^2<q/(2p)<q/(p+q)<1-k/q .
$$

The second inequality uses $4p^2<q^3$, the third uses $p>q$, and the fourth uses $k<pq/(p+q)$. Since $d\ge1$ and $k<q$, this implies $Br/p^4=d-R>dk/q$, hence $dp^4<q^2r$.

Multiplication of $gS=Np^4r^2+(k-1)q$ by $\ell^2$ gives the exact residual $S(X-g\ell^2)=Np^4d(2T-d)-(k-1)q\ell^2$. It is strictly positive because $d(2T-d)=d(2\ell r+d)>\ell r$, $N>k-1$, and $p^4r>q\ell$. For the upper bound use $T<Ap$, $dp^4<q^2r$, $N<q$, $A<q^2$ and $S>q^9$. This bounds $X-g\ell^2$ strictly by $2pr/q^4<8$.

Set $w=N/2$. Since $S=(q+1)(q^8+q^6+q^4+q^2+1)$, the exact Euler equation divided by two yields

$$5\,\frac{q+1}{2}\,g \equiv w+(w-1)q \pmod8.$$

The five powers in the second factor are each $1\bmod8$, as is $(p^2r)^2$. Since $q\equiv1\bmod4$, $(q+1)/2$ is odd, so the coefficient of $g$ is invertible modulo 8. Also $\ell^2\equiv1\bmod8$. The forced residue therefore applies to $g\ell^2$. Its distance below $X$ belongs to $(0,8)$, so the next integer in its residue class lies strictly above $X$. This proves the asserted largest **strictly** smaller integer, including the endpoint issue when $X$ is integral. Both target rationals and the residue class use only $k,q,p$.
