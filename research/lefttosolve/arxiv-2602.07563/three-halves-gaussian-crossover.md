# Gaussian fluctuations of the binomial death moments at the three-halves scale

For every fixed $c>0$ there exists $k_0(c)$ such that the whole matching disk is zero-free for $k\ge k_0(c)$ and $\max(m,n)\ge c k^{3/2}$. Equivalently the maximal longer dimension of any rank-$k$ counterexample, with the empty maximum taken as zero, is $o(k^{3/2})$. This qualitative bound improves the [explicit three-halves estimate](uniform-three-halves-rectangle.md). The proof identifies the complex Gaussian correction to the first-moment approximation. No positivity interpretation of this Gaussian correction is needed.

Throughout, transpose to $m\ge n$, use $u=kz/(mn)$, $\theta=k/m$, $\lambda=k^2/m$, and suppose $\lambda/\sqrt{k}\le A$ for a fixed finite $A$. We use the notation and verified queue identities from the [factorial moment proof](uniform-three-halves-rectangle.md). Thus $r_j=v_{j,1}$, $s_j=r_j-r_{j-1}$, $e_j=\max(|s_j|,|r_j|/j)$, and $t_{j,d}$ are the moments centered at their actual first moment $r_j$. Uniformly,
\[
 \sup_j e_j=O(\log(2k)/k),\qquad \sum_{j\le k}e_j^2=O(1/k).
 \tag{1}
\]
The estimates hold on every prefix. If $I=[(1-\tau)k,k]$, then
\[
  \sum_{j\in I} k e_j^2=O\big((\tau+1/k)(1+\log^2(1/(\tau+1/k)))\big)
 \tag{2}
\]
for $0<\tau<1/4$, by the explicit pointwise logarithmic bound and integration from zero (changing the absolute constant covers the integer endpoints).

## A Gaussian rather than factorial bound at moderate degrees

For an absolute $B$ and all sufficiently large $k$,
\[
 |t_{j,d}|\le\sqrt{d!}\,(B/\sqrt{k})^d
 \quad (0\le d\le \min(j,k^{2/3})).
 \tag{3}
\]
Use $b_0=1/\sqrt{k}$ and $b_j^2=b_{j-1}^2+10^6 e_j^2$ in the earlier induction. In degree $d$, put $\eta=\sqrt{d}\,e_j/b_j$. Uniformly on the stated degrees, (1) gives $\eta=O(k^{-1/6}\log(2k))=o(1)$. For large enough $k$ even $10^6\eta^2\le1$. Under normalization by $\sqrt{d!}\,b_j^d$, the binomial coefficient of the $h$-th translation term costs $\sqrt{(d)_h}/h!\le d^{h/2}/h!$. Thus the bounds $|S_l|/(\sqrt{l!}\,b_j^l)\le2$ and $|R_d|/(\sqrt{d!}\,b_j^d)\le2\eta^2$ in the earlier proof still apply, with the same $\eta$ bounding all $l\le d$. Each one-step lower-degree multiplier now costs at most $\sqrt{d}\,e_j/b_j$, also equal to $\eta$. All three error terms in the earlier inequality (5) retain the bounds $74\eta^2+18g\eta+17\eta\sqrt g$, where $g=1-|A_d|$.

The old degree-$d$ moment gains $(b_{j-1}/b_j)^d=(1-10^6e_j^2/b_j^2)^{d/2}\le\exp(-10^6\eta^2/2)\le1-(10^6/4)\eta^2$. The radius budget still exceeds $2500\eta^2$, and $\eta<1/50$, so the [same numerical comparison](three-halves-constant.md) closes the induction. Equation (1) bounds $\sqrt{k}b_k$ absolutely. This proves (3).

Let $U_{j,d}=k^{d/2}t_{j,d}$, $U_{j,0}=1$, $U_{j,1}=0$. For each fixed degree these quantities are bounded uniformly. In the normalized terminal sum after removing $(1+\theta r_k)^k$, (3) now gives the summable majorant $(2AB)^d/\sqrt{d!}$ up to $k^{2/3}$. Higher degrees contribute $o(1)$ by $|t_{k,d}|\le14^d$ and $\sum_{d>k^{2/3}}(28A\sqrt k)^d/d!=o(1)$. These bounds justify passing from each finite-degree limit to the entire terminal series at every fixed $A$.

## The regular limiting rows

Consider any subsequence with $k\to\infty$. Extract further so $k/n\to\xi\in[0,1]$, $u\to v$ in the closed unit disk, and $\lambda/\sqrt k\to L\in[0,A]$. Write
\[
 x(s)=1-\frac{s v}{1-\xi+\xi s}\qquad(0<s\le1).
\]
First suppose $(\xi,v)\ne(1,1)$. From the [first-moment continuum equation](uniform-rectangle-poisson.md), $r_{\lfloor ks\rfloor}\to f(s)$ uniformly on compact regular intervals, and $f'=(1-f/s)/x$. Indeed the limit is the unique bounded solution at zero, as proved there. The exact scalar first-moment row gives $k s_j=k(1-A_1)(h_j-r_{j-1})\to f'(s)$ uniformly on the same intervals. The degree coefficients have $k(\gamma_j+1/j)\to1/(s x(s))$. These conclusions extend over $s=1$ if $v\ne1$.

Fix any finite degree $d$. In the finite-dimensional algebra of polynomials modulo $w^{d+1}$, define $V_j(w)=\sum_{l=0}^d U_{j,l}w^l/l!$ and $D=w\,\partial_w$. For $j>d$ the entire centered recurrence in that algebra is exactly
\[
 [1+(\delta-\rho)\sqrt{k}w+\gamma_j D]V_j
 =e^{\delta\sqrt{k}w}[1-\rho\sqrt{k}w-D/j]V_{j-1},
 \quad \delta=-s_j,\quad \rho=r_{j-1}/j.
\tag{4}
\]
This follows by translating the original degree row, including the derivative of the translated old sequence. On any compact regular interval, $\delta,\rho,\gamma_j=O(1/k)$. The two sides have identical terms of first order in $\delta\sqrt{k},\rho\sqrt{k}$ applied to $V_{j-1}$. Inverting the left operator, a perturbation of the identity of size $O_d(k^{-1/2})$, first gives $V_j-V_{j-1}=O_d(1/k)$ and then
\[
 V_j-V_{j-1}=-(\gamma_j+1/j)D V_{j-1}
    + k(\delta^2/2-\delta\rho)w^2 V_{j-1}+O_d(k^{-3/2}).
 \tag{5}
\]
Taylor expansion is in a fixed finite-dimensional algebra and the $V_j$ are uniformly bounded there by (3).

Linear interpolation, equicontinuity and Riemann sums in (5) give, along a further subsequence, locally uniform limits satisfying
\[
 \partial_s V=-\frac1{s x(s)}D V
    +\big(f'(s)^2/2+f'(s)f(s)/s\big)w^2 V.
 \tag{6}
\]
The constant term is one and the linear term zero. Write $W$ for the limiting second moment, so $W'=-2W/(sx)+f'^2+2f'f/s$. The truncated Gaussian $\exp(Ww^2/2)$ satisfies (6) coefficientwise, including the constant term. It must equal $V$: inductively the coefficient of degree $l\ge1$ in the difference solves the homogeneous equation $Y'=-lY/(sx)$; boundedness at zero and $\Re(1/x)\ge1/2$ force $Y=0$. Here $W$ itself is bounded, by (3). For $v\ne1$ the endpoint therefore has Gaussian moments with parameter $W(1)$.

## Damping at a singular endpoint

The following consequence of the [true centered error row](uniform-three-halves-rectangle.md) is useful also for the joint singularity. Put $g_{j,d}=1-|A_d|$, $E_j=\sqrt{k}\,e_j$. For a fixed $d\ge2$, the previously proved uniform bounds on lower scaled moments imply
\[
 |U_{j,d}|\le (1-g_{j,d}) |U_{j-1,d}|
       + C_d[E_j\sqrt{g_{j,d}}+E_j^2].
 \tag{7}
\]
In fact the old translation after removal of its constant and linear parts costs $O_d(E_j^2)$. The term with coefficient $d(d-1)\delta/j$ costs $O_d((d/j)E_j)$, bounded by $O_d(E_j\sqrt{g_{j,d}})$. The scaled difference at degree $d-1$ costs $O_d(|1-A_{d-1}|+E_j)$ by (2) of that proof, and $|1-A_{d-1}|\le\sqrt{2g_{j,d}}$. This proves (7). Upon iteration from row $J$ to $j$, the weights $p_l=\prod_{l<i\le j}(1-g_{i,d})$ satisfy $\sum_{J<l\le j}p_l g_{l,d}\le1$. Cauchy–Schwarz gives the propagated forcing in (7) bounded by
\[
 C_d\left[\left(\sum_{l=J+1}^j E_l^2\right)^{1/2}
                 +\sum_{l=J+1}^j E_l^2\right].
 \tag{8}
\]
The initial coefficient is multiplied by $\prod_{J<i\le j}(1-g_{i,d})$.

Suppose now $v=1,\ \xi<1$. Set $J=\lfloor(1-\tau)k\rfloor$. The upper limit of the initial multiplier at stage $k$ is zero for every fixed $\tau>0$. Indeed on each compact real subinterval $1-\tau<s<1$ one has $k(1-|A_d|)\to d/(s x(s))$, and the integral of this quantity diverges as the upper endpoint rises to 1, because $x(s)=(1-\xi)(1-s)/(1-\xi+\xi s)$. Equation (2) makes (8) arbitrarily small as $\tau\downarrow0$. Thus $U_{k,d}\to0$ for every $d\ge1$.

## Joint saturation and the pole

Suppose $\xi=v=1$. On every fixed macroscopic interval $s_0\le j/k\le1$, the proof of the [logarithmic rectangle theorem](uniform-log-rectangle.md) gives
\[
 k s_j\to1,\qquad k r_{j-1}/j\to1,\qquad x_j\to0,
 \qquad \Delta(jx_j)=o(1),
 \tag{9}
\]
uniformly. We give details for the increment assertion. In the notation of that proof $p_j=\Delta h_j/(1+\Delta U_j-u\Delta V_j)$ with $U_j=(j-1)/(1-j/m)$, $V_j=U_j a_j$. On a fixed macroscopic interval both bounded monotone increments $\Delta U_j$ and $\Delta V_j$ converge to 1 uniformly, by their explicit derivatives there and $\theta\to0$, $(n-k)/k\to0$. Consequently $kp_j\to1$ and its total variation there tends to zero, since the total variation of each of these monotone increments and of $k\Delta h_j$ tends to zero. The contraction for $B_j$ in the three-halves proof propagates the bounded initial error in $ks_j-kp_j$ at $\lfloor\epsilon k\rfloor$ by at most $C(\epsilon/s_0)^{1/3}$ throughout $j/k\ge s_0$. Sending $\epsilon\downarrow0$ proves the first assertion. The second follows by summation, using the global $|ks_j|=O(1)$ in this aspect range. The last two follow directly from $a_j$ and $j|\Delta a_j|=o(1)$ on these intervals.

The exact second centered moment, multiplied by $k$, satisfies
\[
 U_{j,2}=A_2 U_{j-1,2}+k T_2[(1-2/j)\delta^2-2r_j\delta/j].
\]
By (9) the last term is $T_2(3+o(1))/k$. The trial sequence $Y_j=3j x_j/[2k(1-j/m)]$ has magnitude $o(1)$ and consecutive differences $o(1/k)$ on each fixed macroscopic interval. Since $(1-A_2)Y_j=3T_2/k$, its residual in the last display is $o(1/k)$. Propagate its bounded initial error from $\lfloor\epsilon k\rfloor$ with $|A_2|\le1-2/(3j)$, and then send $\epsilon\downarrow0$. This proves $U_{j,2}\to0$ uniformly for $j/k\ge s_0$, for every $s_0>0$.

Inductively suppose the scaled moments of orders $1$ through $d-1$ vanish uniformly on every such tail, for a fixed $d\ge3$. The same derivation as (7) gives on any fixed tail
\[
 |U_{j,d}|\le (1-g_{j,d})|U_{j-1,d}|
   +o(1)[E_j\sqrt{g_{j,d}}+E_j^2]+O_d(E_j^3),
 \qquad E_j=O(k^{-1/2}).
 \tag{10}
\]
To verify the vanishing multipliers, the quadratic translation remainder carries $U_{j-1,d-2}=o(1)$, and terms of translation order three or greater cost $O_d(E_j^3)$. The translated degree $d-1$ multiplying $\delta/j$ is $o(1)$. The scaled $D_{d-1}$ multiplying the last coupling in the centered row is $o(1)|1-A_{d-1}|+o(1)E_j+O_d(E_j^2)$. This follows by its exact equation: its first term is $(A_{d-1}-1)S_{d-1}$ after scaling, its second term carries $U_{j,d-2}=o(1)$, and the last carries the scaled $D_{d-2}=o(1)$, because both actual and shifted degree $d-2\ge1$ vanish. This includes $d=3$, for which the old linear term in the translation is $O(E_j)$. By (1), (8), and $k\sup E_j^3=o(1)$ on this aspect range, all the forcing in (10) sums to $o(1)$ on a fixed tail. The bounded starting value at $\epsilon k$ is suppressed on $j/k\ge s_0$ by $C(\epsilon/s_0)^{d/3}$. This proves the induction and hence the endpoint assertion for joint saturation.

## Terminal nonvanishing

In each possible subsequence there is a further subsequence where all terminal scaled moments tend to the moments of $\exp(W_* w^2/2)$, with the finite complex $W_*=W(1)$ in the regular case and $W_*=0$ at the singular endpoint. The terminal sum, divided by the no-death contribution and $(1+\theta r_k)^k$, is
\[
 \sum_{d=0}^k\frac{(k)_d}{k^d}
   \frac{U_{k,d}}{d!}\left(\frac{\lambda/\sqrt{k}}{1+\theta r_k}\right)^d .
\]
As $\theta\to0$, the summable bounds after (3) give limit $\exp(W_* L^2/2)\ne0$. A sequence of counterexamples under the dimension condition would give zero along every such subsequence. This contradiction proves the assertion, uniformly over all shorter dimensions and the full complex disk.
