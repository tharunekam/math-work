# Separation from rational directions using the exact set of offsets

Let $L$ be the common LCM of two hypothetical disjoint blocks of length
$k\ge2$ with nonnegative starts $n,m$ and $m\ge n+k$. Put
$x=n+(k+1)/2$, $y=m+(k+1)/2$, and $c=1.03883$.
Write $\lambda_s=\operatorname{lcm}(1,\ldots,s)$; we use the established
bound $\lambda_s<e^{cs}<3^s$ from ../DENOMINATOR_SIX.md.

## The starts differ by more than 65 block lengths

Write $\delta=m-n$, $s=2k-1$, and $T=\delta+k-1$. For every
maximal prime power in the common LCM $L$, choose one owner $n+i$ and
one owner $m+j$. Their difference is positive and belongs to
$[\delta-k+1,T]$. Hence $L$ divides the LCM of these $s$ integers.

For any positive interval of length $s$ ending at $T$, the product
divided by the LCM is a multiple of $s!/\lambda_s$. For each prime
power $q\le s$, at least $\lfloor s/q\rfloor$ entries are divisible
by $q$; the product retains at least $\lfloor s/q\rfloor-1$ such
factors after choosing an owner for the LCM. Summing over powers
proves the assertion. The LCM of this interval is consequently at
most $\lambda_s\binom{T}{s}\le e^{cs}T^s/s!$. In the later original
block the product divided by its LCM divides $(k-1)!$, by the
corresponding upper counts. We conclude that
$$
 \frac{T}{k}>
 e^{-c}\left[k\left(\frac{m}{k}\right)^k
            \prod_{r=k}^{2k-1}\frac{r}{k}\right]^{1/(2k-1)}.
$$
Since $\log t$ increases,
$$
 \sum_{r=k+1}^{2k}\log(r/k)\ge k\int_1^2\log t\,dt
 = k(\log4-1).
$$
Replacing $2k$ by $k$ in the product costs a factor of 2; since $k\ge2$,
$k\prod_{r=k}^{2k-1}(r/k)\ge(4/e)^k$. The base
$4m/(ek)>1$, so
$$
 \boxed{\quad\frac{m-n+k-1}{k}>
         2e^{-1/2-c}\sqrt{m/k}.\quad}
$$
The certified unrestricted finite box and prime interval theorem in
../UNRESTRICTED_BOX.md imply $m/k>24000$. The rational exponential
check $e^{1+2c}<22$ and $4\cdot24000>66^2\cdot22$ now give
$m-n+k-1>66k$, hence $m-n>65k+1$. The singleton case $k=1$
cannot produce a collision.

## Power separation at any fixed rational slope

Let $u\ge2$, $v\ge1$ be coprime, put
$$
 h=(k-1)/2,\qquad H=|v y-u x|+(u+v)h,\qquad
 C_u=\prod_{p\mid u}p^{1/(p-1)}\le u.
$$
For every such direction, independently of the actual slope $y/x$,
$$
 \boxed{\quad
   H>\frac{k}{3e C_u}
    \left(\frac{2u m}{(u+1)k}\right)^{1/(u+v)}.
 \quad}
$$
The nonzero translate in the projected differences is retained here.
At each fixed $u/v$ this gives a power of $m/k$ in the lower bound for
distance from the line, in addition to the earlier logarithmic bound.

Keep the $t$ later terms $B$ not divisible by $u$, with LCM $A$.
As proved by counting multiples in ../DENOMINATOR_SIX.md,
$$
 A>\left(\frac{2u m}{(u+1)k}\right)^t,
 \qquad t\ge\frac{(u-1)(k-1)}{u}.
$$
In particular $t>0$. Each maximal power for $A$ occurs in a
kept $B$ and an earlier $N$, hence in the nonzero difference $v B-u N$,
whose absolute value is at most $H$.

Group the $B$ by their nonzero residue $r$ modulo $u$. If the group
contains $t_r$ terms and begins at $B_0$, they are $B_0+u j$,
$0\le j<t_r$. As $N$ varies in the earlier block, the differences
belong to an arithmetic progression with step $u$ from
$v B_0-u(n+k)$ to $v B_0+u[v(t_r-1)-(n+1)]$. It has
$\ell_r=k+v(t_r-1)$ terms, all nonzero since $v B_0\not\equiv0\bmod u$.
The intermediate terms of this progression also have absolute value
at most $H$ regardless of sign. For $J$ nonempty groups, let
$S=\sum_r\ell_r=J(k-v)+vt$. If $k<v$ then $S\le vt$.
Otherwise $J(k-v)\le(u-1)(k-1)\le ut$. Thus $S\le(u+v)t$ always.

Consider one of these progressions, of length $\ell=\ell_r$. For
$p\nmid u$, its residue classes modulo every $p^e$ cycle with unit
step. The product divided by its LCM therefore contains the
prime-to-$u$ part of $\ell!/\lambda_\ell$. For $p\mid u$,
$v_p(\ell!)=\sum_e\lfloor\ell/p^e\rfloor\le\ell/(p-1)$.
It follows that the progression LCM is at most
$$
 \frac{H^\ell\lambda_\ell C_u^\ell}{\ell!}
 \le\left(\frac{3e C_u H}{\ell}\right)^\ell,
$$
using $\ell!\ge(\ell/e)^\ell$. Multiplying over all groups bounds
$A$. Since every $\ell_r\ge k$,
$$
 \left(\frac{2u m}{(u+1)k}\right)^t < A
 \le \left(\frac{3e C_u H}{k}\right)^S.
$$
The base on the left exceeds one ($m\ge k$), and the last base
therefore exceeds one also. Since $S\le(u+v)t$, the boxed estimate
follows.

The square-root estimate for $u=v=1$ uses disjointness to make every
difference positive. The residue-class argument for $u\ge2$ works
for both signs of $v y-u x$ and when that expression is zero.
