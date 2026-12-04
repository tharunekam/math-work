# Full-equation restrictions for the two orders of the exponent pattern (4,9,2)

This private record concerns odd $k\ge3$, distinct primes $p,q,r$ with $r>\max(p,q)$, and the equation $k\sigma(p^4q^9r^2)=(k+1)p^4q^9r^2+k-1$. The order of $p$ and $q$ may be either one. This work gives no example or contradiction for the entire pattern.

## Exact identities

Write $N=k+1$, $C=N(p-1)(q-1)$, $T=p+q-1$, $\ell=pq-NT$, and $d=C-\ell r$. Define

$$H=\frac{kq}{p^4}+\frac{kp}{q^9}-\frac{k}{p^4q^9},\qquad D=\frac{(k-1)(p-1)(q-1)}{p^4q^9}.$$

Multiplying the original equation by $(p-1)(q-1)/(p^4q^9)$ gives $Cr^2=(C-\ell-H)(r^2+r+1)-D$, since $C-\ell=kpq$. Dividing by $r+1$ gives

$$d=Hr+\frac{\ell+H+D}{r+1},\qquad J=(r+1)d-\ell=H(r^2+r+1)+D.$$

Also $d(r^2+r+1)=C+Jr$, so $dJ=HC+HJr+dD$. These formulas hold independently of the quadratic root type. In the notation $F=\sigma(p^4)$, $S=\sigma(q^9)$, $K=kFS$, $L=Np^4q^9-K$, the full equation becomes $Lr^2=K(r+1)-k+1$. Necessarily $L>0$, and

$$ K=L(r-1)+\frac{L+k-1}{r+1}.$$

The last fraction is positive and strictly smaller than $L$, since $Lr=K+(K-k+1)/r>k-1$. Thus with $(t,e)=\operatorname{divmod}(K,L)$ the sole possible completion is $r=t+1$. It is a solution precisely when $e(t+2)=L+k-1$ and the prime and order conditions hold. This is an all-ratio check for each triple $(k,p,q)$; it places no finite upper bound on the triples.

## Fixed rational slopes

Consider a sequence of putative solutions with $a=\min(p,q)\to\infty$ and $p/q\to x$ for $0<x<\infty$. If $q<p$, the small-$r$ branch requires $p^5>q^6/3$ and so eventually cannot occur. In both orders the previously proved large-$r$ estimates give $r>q^2$ and $0<\ell<a-N$. Thus $r<C/\ell=O(a^3)$, and the exact expression above gives $d=kqr/p^4+O(1/a)$. Also $N=(pq-\ell)/(p+q-1)$ gives $p/k\to 1+x$.

The positive odd Euler defect $g$ satisfies $kp^4r^2<gq^9<Np^4r^2$. For the upper inequality use $gS=Np^4r^2+(k-1)q$ and $S-q^9\ge q^2>(k-1)q$. Substituting the expression for $r$, and using $d\ge1$, gives

$$\frac{g}{d^2}\longrightarrow x^{11}(1+x).$$

Suppose $x=m/n$ with $m,n$ coprime positive integers. If $d$ does not tend to infinity there is a subsequence with both $d$ and $g$ constant. It would satisfy $n^{12}g=m^{11}(m+n)d^2$. The two sides have opposite parity for every parity choice of coprime $m,n$, since $g,d$ are odd. Therefore $d\to\infty$. From $\ell r<C$ and $d=kqr/p^4+O(1/a)$ it follows that $\ell d=O(a)$ and $\ell=o(a)$.

Set $z=np-mq$, $v=m+n$ and $I=mn(T+2)+(n-m)z-v^2N$. Direct expansion gives

$$v^2\ell=T I+(m+z)(n-z).$$

Here $I\ge1$, because $(m+z)(n-z)\le v^2/4$ and $\ell\ge1$. Along the sequence,

$$\bigl(z+(m-n)/2\bigr)^2=T I-v^2(\ell-1/4)\ge T-o(a).$$

In particular $\liminf |np-mq|/\sqrt{p+q}\ge1$ on every such rational slope. This rules out strips of width $o(\sqrt a)$ around every fixed rational slope. Sequences with irrational limiting slope, larger displacement, or unbounded ratio remain possible.

## An explicit diagonal bound

Let $\delta=|p-q|$, $a\ge1024$, $t=\delta/a\le 1/32$, $b=\max(p,q)$. The small-$r$ branch cannot occur because $p/q\le33/32$ contradicts $p^5>q^6/3$ when $q<p$. We have $a/2<N<b/2$. For the lower inequality use $2N-a=[a(\delta+1)-2\ell]/T$ and $0<\ell<a$. The upper follows from $N<pq/T\le b/2$. Write $E=d-kqr/p^4$. The exact identity gives $0<E<2/a$. Indeed $r<C<b^3$, $r>q^2\ge a^2$, $H<2/a^2$, $D<2/a^{10}$, and the additional contribution $(H-kq/p^4)r$ is less than $b^5/a^9$. Since $2/a\le t$, the bounds for the Euler defect imply

$$ 2(1+t)^{-12}(1-t)^2<\frac{g}{d^2}<2(1+t)^{12}\frac{1+2t}{1-t}.$$

For the upper estimate use $1+1/k<1+2t$. For $t\le1/32$, $(1+t)^{12}\le1+18t$ by $12(33/32)^{11}<18$, and $(1+2t)/(1-t)\le1+4t$. The lower estimate exceeds $2(1-14t)$ by Bernoulli's inequality. Consequently $1\le|g-2d^2|<50d^2t$. Further,

$$\ell(d-E)<Ckq/p^4< b^5/(4a^4),\qquad d-E\ge(1-t)d,$$

so $\ell d<a/3$ and $4\ell<10\sqrt{a\delta}$. At $m=n=1$ the previous identity becomes $4\ell=TI+1-\delta^2$ with $I=T+2-4N$ positive and odd. Thus

$$ 0<TI+1-\delta^2<10\sqrt{a\delta}.$$

For $a\ge2048$, this implies $\delta^2>2a-12a^{3/4}$ in both orders. Indeed if $\delta>a/32$, then $\delta^2>2a$. Otherwise it suffices to consider $\delta^2\le2a$ and use $I\ge1$ and $10\cdot2^{1/4}<12$. More generally, for bounded $\delta^2/a$ with $a\to\infty$, the only possible limits along convergent subsequences are twice a positive odd integer.

## Smallest-order small-$r$ inversion

In this branch $q<p$, $r^2<3q^2p$, $p^5>q^6/3$, and $d,J$ are positive odd integers with $dJ<(kq)^2/p^3+1/4$. Thus $p^3<4q^4/3$, and for $q\ge1024$ we have $J,d< 3^{3/5}q^{2/5}+1/4<2q^{2/5}$. For $w=dJ$ the exact identities give

$$\frac{wp^4}{q(p-1)(q-1)}-k(k+1)=k(k+1)\alpha+k(1+\alpha)\frac{Jr}{(p-1)(q-1)}+\frac{d(k-1)}{q^{10}},\qquad\alpha=(p^5-1)/q^{10}.$$

The right side is positive and below $2k$ for $q\ge1024$. Indeed $Jr/[(p-1)(q-1)]<2\sqrt3(1024/1023)^2 q^{-1/10}<7/4$, while $p<2q^{4/3}$ gives $(k+1)\alpha<32q^{-7/3}<1/100$, and $d/q^{10}<1/100$. In particular $k(k+1)<wp^4/[q(p-1)(q-1)]<(k+1)(k+2)$. The single product $w$ thus determines $k$ for each fixed pair $p,q$. The bounded program below used the direct enumeration in $N$, independent of this inversion.

## Exact finite result and dependencies

The C++ checker with GMP found zero integer completions, even allowing composite $r>\max(p,q)$ at the final test, for all reduced triples with $\min(p,q)\le10000$. The preliminary restrictions are necessary for prime solutions. The search covers the full quadratic, including both of its root types. It counted 30,426 middle-order and 35,008 smallest-order large-$r$ candidates. The small-$r$ branch supplied 473,062,686 triples before the joint remainder filters, after which zero remained.

For large $r$, $a=\min(p,q)$ and $b=\max(p,q)$ satisfy $0<(a-N)b-N(a-1)<a-N$. For each even $4\le N<a$, $b$ is therefore uniquely $1+\lfloor N(a-1)/(a-N)\rfloor$ and the division must be inexact. In middle order $q^4<p^5$. In smallest large order $\ell d<(q-N)^2/p+1/20$ and $(q-N)p=N(q-1)+\ell<q^2$, hence $p^3<20q^4/19$. In smallest small order $p^3<4q^4/3$ as above. Thus in all three cases $3b^3<4a^4$, which justifies the sieve cutoff. In both orders $q\equiv1\pmod{12}$ by the Euler-prime restriction modulo four and the original equation modulo three (if $q\equiv-1\bmod3$, $3\mid\sigma(q^9)$ but the right side is $-2\bmod3$). All primes dividing the solution exceed $k\ge3$.

In smallest small order enumerate prime $q,p$ in the stated bounds. From $0<\ell r<C$ and $r>p$ follows $0<\ell<N(q-1)$. This gives $pq/(p+2q-2)<N<pq/(p+q-1)$. The test recovers $r,d$ by quotient and remainder of $C$ by $\ell$. For this step one needs $0<d<\ell$, which follows from $\ell=(r+1)d-J$ and $J<q<r$. Here $d,J<q$ for $q\ge13$ because $dJ<3^{3/5}q^{2/5}+1/4<2\sqrt q+1/4<q$. The checker enforces the upper bound on $dJ$ using integer arithmetic. The final $K,L$ divisibility test uses GMP. The only fixed-width powers large enough to require more than 64 bits use signed 128-bit integers; the supported bound of 100,000 keeps these products below $2^{127}$. The completed run used 10,000.

The inherited branch restrictions and defect identities are stated in the restored notes `mccranie-euclidean-independent/smallest-near-diagonal.md`, `mccranie-euclidean-independent/smallest-singular-exclusion.md` and `mccranie-residual-review-20261203/middle-singular-exclusion.md`. The global parameter ranges above remain infinite. Neither this calculation nor the analytic restrictions prove McCranie's conjecture or establish upstream acceptance.

To reproduce the recorded run on Linux with GCC and GMP, compile `check.cpp` with `c++ -O3 -std=c++17 check.cpp -lgmpxx -lgmp -o check-local`, then run `./check-local 10000`. The exact stdout is in `check-10000.log`.
