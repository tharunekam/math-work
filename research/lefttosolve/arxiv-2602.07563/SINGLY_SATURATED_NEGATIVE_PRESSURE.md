# A uniform negative-mark pressure profile at a singly saturated face

Fix $0<\tau=k/m<1$ with $c=1-\tau>0$, and let $h=k/(n-k)\ge1$. The negative-real pressure profile has a unique continuous limit as $h\to\infty$. The limit has an analytic continuation in the mark with a quantitative radius independent of $h$. More precisely, at every $-1\le u_0\le0$, the scaled profile is holomorphic on
\[
 |u-u_0|<c^8/200000
\]
in the uniform norm, including at $h=\infty$. This statement concerns the stationary pressure equation. Transferring it to the actual matching transform with a vanishing short-side surplus requires additional finite-rank estimates.

## Scaling and endpoint control

Use the stationary fields from [the real-diameter proof](UNIFORMLY_NONSATURATED_FULL_DIAMETER_STRIP.md). Put $\xi=x/h\in[0,\tau]$, $l=\tau-\xi$, $S=\tau/h+l$, $B=-(1+1/h)u_0\in[0,2]$, $w=y/h$, and $W=Y/h=c+w$. In these units the exact equations become
\[
 w=\xi-Bfg,\qquad f(\xi)=\int_\xi^\tau\frac{ds}{W(s)},\qquad
 g(\xi)=\frac{w(\xi)}{S(\xi)}-\int_0^\xi\frac{w(s)}{S(s)^2}\,ds .
\]
At finite $h$, $w(0)=0$, $w(\tau)=\tau$, $w'>0$, $c\le W\le1$, and $g' =w'/S$. In particular $g\ge0$ and $l\le f\le l/c$. Differentiation yields
\[
 w'=\frac{W+Bg}{W(1+Bf/S)},\qquad D=W+Bg,\qquad
 (\log D)'=\frac{S+B}{W(S+Bf)} .
\]
Since $S\ge l\ge cf$, it follows that
\[
 (\log D)'\le\frac1W\left(1+\frac{B}{(c+B)f}\right).
\]
Integrating with $f'=-1/W$ and $D(0)=c$ gives
\[
 D(\xi)\le c\,e^{f(0)-f(\xi)}
       \left(\frac{f(0)}{f(\xi)}\right)^{B/(c+B)} .
\]
Thus $w'\le D/c\le C(c)\,l^{-2/(c+2)}$, uniformly for all $h\ge1$ and negative reference marks in the stated interval. The profiles are equicontinuous through the terminal endpoint, with Hölder exponent $c/(c+2)$. Arzelà–Ascoli gives a uniform subsequential limit. On every compact subinterval short of $\tau$ the displayed integral equation passes directly to the limit $S=l$. Both endpoint values pass by uniform convergence. The limit is nondecreasing and $g\ge0$ in the open interval, by integrating against its nonnegative Stieltjes derivative, or by convergence of the finite $g$ there.

## The singular operator and uniqueness

On $C[0,\tau]$ define $F(w)=f/l$ and $G(w)=l g$, using terminal values by continuity. The first is the terminal average of $1/(c+w)$; the convention is $F(w)(\tau)=1/(c+w(\tau))$. The linear operator $G$ has norm at most two for every finite $h$ and at $h=\infty$:
\[
 \left|\frac{l}{S}w(\xi)-l\int_0^\xi w(s)S(s)^{-2}\,ds\right|\le2\|w\|_\infty.
\]
At $S=l$, this difference tends to zero as $\xi\uparrow\tau$ for every continuous $w$. For a constant the difference is $l w(0)/\tau$; for a general $w$, replace it by its terminal value on the terminal subinterval, where the error is controlled by its modulus of continuity, and use the factor $l$ on the remaining compact interval. The same terminal value zero holds for finite $h$. This proves $F(w)G(w)=fg$ extends continuously and depends analytically on $w$ whenever $c+w$ is uniformly separated from zero.

For two real profiles in the class just obtained at the same $S,B$, write $\delta=w_1-w_2$. Then for $0\le\xi<\tau$,
\[
 (1+B f_1/S)\delta
 =B g_2\int_\xi^\tau\frac{\delta}{W_1 W_2}
   +B f_1\int_0^\xi\frac{\delta}{S^2}.
\]
The right-hand operator is positive. On the weight $W_2$, the right side equals $B f_1(W_2/S-c/S(0))$. After division by $1+B f_1/S$, its ratio to the weight is at most $1-(1+B/c)^{-1}$ because $f_1/S\le 1/c$. This contraction is uniform across the singular limit. The functions involved are continuous at the endpoint after multiplication, since $l g_2\to0$, $l\int_0^\xi\delta/S^2$ is bounded with a terminal limit, and $f_1/l$ is continuous. Thus the profiles coincide. All subsequences have the same limit and the entire finite-$h$ family converges for fixed $u_0$.

For the derivative of the residual $R(w,B)=w-\xi+B F(w)G(w)$ take both profiles equal. In the norm $\sup|\delta|/W$, the preceding right-hand operator after division remains a strict contraction. The multiplying function $1+B f/S$ is positive and at least one, with continuous terminal value for finite $h$ and for $h=\infty$ separately. The Neumann series therefore inverts the derivative on all of $C[0,\tau]$, with ordinary uniform operator norm
\[
 \|D_w R^{-1}\|\le (1+B/c)/c\le3/c^2 .
\]
Here the inverse means the inverse of the linear derivative at the real stationary point. At the terminal endpoint for $h=\infty$, the separate multiplication and integral limits in that derivative cancel, leaving the identity contribution from $w$ as required.

## Explicit analytic neighborhood

On a complex uniform ball of radius $r=c^5/2304$ about the real profile, $|c+w|\ge c/2$ and $\|w\|\le3/2$. The bounds on $F,DF,D^2F$ are respectively $2/c,4/c^2,16/c^3$, and those on $G,DG$ are $3,2$. Hence for $H=FG$,
\[
 \|H\|\le6/c,\qquad \|DH\|\le16/c^2,\qquad \|D^2H\|\le64/c^3 .
\]
Let $\delta_B=c^8/100000$, fix $|B'-B|<\delta_B$, and iterate $w\mapsto w-L^{-1}R(w,B')$ with $L=D_wR(w_0,B)$ the real reference derivative. Its Lipschitz constant on the closed ball is at most
\[
 (3/c^2)(192r/c^3+16\delta_B/c^2)
 \le 1/4 +48/100000 < 1/2 .
\]
Its displacement of the center is bounded by $18\delta_B/c^3<r/2$. The iterates stay in the ball and converge uniformly to the unique local solution, holomorphic in $B'$ as a uniformly convergent sequence of analytic functions on smaller disks. Since $|dB/du|=1+1/h\le2$, the asserted mark radius follows. The same proof applies verbatim to $S=l$, based on the limiting real profile. At $u_0=0$ the real profile is $w=\xi$.

The uniform estimates also control the physical quantile slope before the limit. If $Q=hq$ and its argument is the original label $r=\xi/\tau$, then $Q'(r)=\tau/[W(S+B f)]$. In particular $Q(r)$ is comparable to the logarithm of $(\tau+\tau/h)/(\tau(1-r)+\tau/h)$, with constants depending only on $c$. This explains the unbounded terminal cutoff on the saturated face and identifies the endpoint that remains to be treated in a finite-rank lifting argument.
