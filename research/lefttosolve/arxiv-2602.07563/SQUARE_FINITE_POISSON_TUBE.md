# An exact finite-square Poisson product and a uniform first-pole tube

Let $C_k$ denote the minimum perfect matching cost on the literal $k$-by-$k$ iid rate-one exponential board. Write $F_k(z)=\mathbb E e^{z C_k}$, $u=z/k$, and $t=k^2(1-u)$. Use the finite pole normalization
\[
 F_k(ku)=\frac{(k-1)!}{k^{k-1}}(1-u)^{-(2k-1)} S_k(t).
\]
The following bounds hold for every finite $k$.

* If $t=r+ih$, $r\ge1$, and $|h|\le\sqrt r/256$, then $S_k(t)\ne0$. This gives nonvanishing of the actual matching transform on this region, in particular on its intersection with $|u|<1$. More generally, for $a+ib=1/t$ and $a>0$, the sufficient condition is $128\sqrt2\, |b| a^{-3/2}<1$.
* On the positive axis, $\log S_k(x)\le64\sqrt x$ for every $x>0$. For $k\ge2$ and $1\le x\le k^2$, $\log S_k(x)\ge\sqrt x/(512e)$.
* The limiting square profile $S$ has the same uniform upper bound, square-root lower bound for $x\ge1$, and zero-free tube. Thus the positive growth is of order $\sqrt x$ in both the limit and the stated finite window.

In physical coordinates the displayed finite tube permits $|\Im u|\le\sqrt{1-\Re u}/(256k)$ when $1-\Re u\ge k^{-2}$. Its width and its proof are uniform over all ranks even for unbounded $t$. The result leaves complex directions farther from the positive $t$-axis open.

## The Poisson product at finite rank

Use the exact finite square row and its physical normalization from `SQUARE_SPACINGS_POISSON_PROFILE.md` (blob `dc25b4e8328ba758721cfd0e48b9b842b1be034f`) and `SQUARE_FIRST_ZERO.md`. Put $n=k-s$, $1\le s<k$. For $p_{s,0}=1$, zero exterior entries, and $1\le d\le n$, the row at $t>0$ is
\[
 [sdk/(nt)+1-d/n]p_{s,d}
 =p_{s+1,d}+(n-d+1)p_{s,d-1}/k,\qquad S_k(t)=\sum_d p_{1,d}.
\]
For $G_s(y)=\sum_{d=0}^{n}p_{s,d}y^d$, $G_k=1$, and $c_s(t)=(ks/t-1)/(k-s)$, this is the polynomial identity
\[
 (c_s(t)+y/k)yG_s'(y)=((k-s)y/k-1)G_s(y)+G_{s+1}(y).                 \tag{1}
\]
The constant terms match. The outside degree $n+1$ matches because the derivative cancels the top birth term.

Let $N(v)$ be a unit-rate Poisson process with successive jump times $T_1,\ldots,T_{k-1}$, and set $s(v)=1+N(v)$ before $T_{k-1}$. Define
\[
 I_j(t)=\int_0^{T_j}\exp\!\left[-\int_0^v c_{s(w)}(t)\,dw\right]dv .
\]
Then, for every $\Re(1/t)>0$,
\[
                    S_k(t)=\mathbb E\prod_{j=1}^{k-1}(1+I_j(t)/k).       \tag{2}
\]
For a proof first take real $t>0$. In state $s$ evolve $Y'=-(c_s+Y/k)Y$ up to a rate-one jump to $s+1$, maintaining continuity of $Y$. Start at $Y(0)=1$. The reward rate is $(k-s)Y/k$. For a fixed state and initial $y\ge0$ the flow and reward factor to time $v$ are
\[
 Y(v)=\frac{y e^{-c_s v}}{1+(y/k)\int_0^v e^{-c_s b}db},\qquad
 \exp\!\int_0^v (k-s)Y(b)/k\,db
    =\left(1+(y/k)\int_0^v e^{-c_s b}db\right)^{k-s}.
\]
Equation (1), integrated along this flow with the Poisson survival $e^{-v}$, identifies $G_s(y)$ with the expectation of the reward factor times $G_{s+1}$ at the jump. The terminal term at infinite holding time vanishes. Indeed $Y$ is bounded for fixed $s,y,t$, and the reward factor grows at most polynomially if $c_s\ge0$, while for $c_s<0$ its exponential growth rate is $(k-s)(-c_s)=1-ks/t<1$. Iteration gives $G_1(1)$ as the expected product over all intervals. Globally the flow denominator at time $v$ equals $1+k^{-1}\int_0^v\exp(-\int_0^b c_{s(w)}dw)db$. The reward factor on an interval is the ratio of its ending and starting denominators to the power $k-s$. Across jumps this power drops by one, giving exactly (2).

For $\lambda=1/t$, each exponent in $I_j$ is $-\lambda A(v)+D(v)$ with $A(v)=\int_0^v ks(w)/(k-s(w))\,dw\ge0$ and $D(v)=\int_0^v 1/(k-s(w))\,dw$. Expanding the finite product expresses (2) as a Laplace transform $Z_k(\lambda)=\int_{[0,\infty)} e^{-\lambda A}\,d\mu_k(A)$ of a positive measure with an atom of mass at least one at zero. Its integral is finite at all positive real $\lambda$ by the preceding argument. Domination and the identity theorem give (2) throughout the stated half-plane. In particular $S_k(x)\ge1$ is nondecreasing for real $x>0$. The measure may have infinite total mass.

## A uniform square-root bound

The case $k=1$ has $S_1=1$. Take $k\ge2$ and real $x>0$. For $x\le k^2$, the real flow started from $y\in[0,1]$ stays there since $c_s+1/k=s(k^2-x)/(kx(k-s))\ge0$. For nonnegative $A_s$ with $A_k=0$ put $V_s(y)=e^{A_s y}$ and $D_s=A_s-A_{s+1}$. A sufficient condition for $G_s(y)\le V_s(y)$ on this interval is
\[
 (c_s+y/k)y A_s\ge ((k-s)y/k-1)+e^{-D_s y}.                          \tag{3}
\]
In fact the left side of (1) applied to $V_s$ then dominates its right side applied to $V_s,V_{s+1}$. Integration along the same flow, or differentiating $e^{-v}$ times the accumulated reward and $V_s(Y(v))$, bounds the one-jump expectation by $V_s(y)$. Backward induction from $s=k$ proves the comparison.

If $0<x\le1$, then $sk\ge2x$ and $c_s\ge s/(2x)$. Choose $A_s=2x/s$ for $s<k$. These values are decreasing, so the right side of (3) is at most $y$ while the left side is at least $y$. This gives $\log S_k(x)\le2x$.

Next take $1\le x\le k^2/4096$ and $L=\lceil\sqrt{2x}\rceil<k$. On $s\ge L$, $s<k$, set $A_s=2x/s$. Here $sk\ge2x$, and the preceding verification still applies. At $1\le s<L$ set
\[
             A_s=A_L+\sum_{j=s}^{L-1}[1+\log(L/j)].
\]
Since $\sum_{j=1}^{L-1}\log(L/j)\le\int_0^L\log(L/v)dv=L$, we have $A_s\le3L\le8\sqrt x$ and $A_s/k\le1/8$. For $D_s=1+\log(L/s)\ge1$ and $0<y\le1$,
\[
 \frac{1-e^{-D_s y}}{y}=\int_0^{D_s} e^{-v}e^{(1-y)v}dv
   \ge 1-e^{-D_s}+(1-2/e)(1-y).
\]
Writing $c_s+y/k=d_s-(1-y)/k$ gives $d_s=s(k^2-x)/(kx(k-s))\ge(1-x/k^2)s/x$. Therefore
\[
     d_s A_s\ge (1-x/k^2)\,2s/L\ge e^{-D_s}.
\]
The last two bounds imply (3): after division by $y$, the right side is at most $e^{-D_s}-s/k-(1-2/e)(1-y)$, while $A_s/k\le1/8<1-2/e$. The case $y=0$ is equality. This proves $\log S_k(x)\le8\sqrt x$ throughout this range.

For $k^2/4096\le x\le k^2$, monotonicity and the physical normalization at $u=0$ give $S_k(x)\le S_k(k^2)=k^{k-1}/(k-1)!\le e^k$ and $k\le64\sqrt x$. For $x\ge k^2$, $u=1-x/k^2\le0$ implies $F_k(ku)\le1$, hence $\log S_k(x)\le k+(2k-1)\log(x/k^2)\le3\sqrt x$, using $\log h\le\sqrt h$ for $h\ge1$. These estimates prove the global upper bound.

For the lower bound let $1\le x\le k^2$ and $\ell=\max(1,\lfloor\sqrt x/4\rfloor)$. Then $\sqrt x/8\le\ell\le\min(\sqrt x,k/2)$. The gamma time $T_\ell$ satisfies $\Pr(T_\ell\ge\ell/2)\ge1/8$ by the second-moment bound since $\mathbb ET_\ell=\ell$ and $\mathbb ET_\ell^2=\ell(\ell+1)$. On this event and $v<\ell/2$ we have $s(v)\le\ell$, so $c_{s(v)}(x)\le2\ell/x$. Every $I_j$ for $j\ge\ell$ is therefore at least $\ell/(2e)$. There are at least $k/2$ such factors. Jensen's inequality in (2), with $\log(1+d)\ge d/2$ for $0\le d\le1$, gives $\log S_k(x)\ge\ell/(64e)\ge\sqrt x/(512e)$.

## Transferring the growth bound to complex nonvanishing

Exponentially tilt $\mu_k$ by $e^{-a A}$ at real $a>0$, normalizing by $Z_k(a)$. Let $M$ denote the tilted mean of $A$. Jensen gives
\[
   aM/2\le \log Z_k(a/2)-\log Z_k(a)\le64\sqrt{2/a}.
\]
Thus
\[
 \left|\frac{Z_k(a+ib)}{Z_k(a)}-1\right|
 \le \mathbb E_a |e^{-ibA}-1|\le128\sqrt2\, |b|a^{-3/2}.                 \tag{4}
\]
When $t=r+ih$, $|b|a^{-3/2}=|h|\sqrt{r^2+h^2}/r^{3/2}$. For $r\ge1$, $|h|\le\sqrt r/256$ the right side of (4) is strictly below one. The displayed physical pole factor is nonzero at these points. On each fixed $t$ with $\Re t>0$, the earlier local uniform convergence $S_k(t)\to S(t)$ passes both growth bounds and the strict lower bound from (4) to the limiting profile; here $Z_k(a)\ge1$. No estimate of a convergence rate, zero grid, or continuation from compact subsets is required for the finite conclusions.
