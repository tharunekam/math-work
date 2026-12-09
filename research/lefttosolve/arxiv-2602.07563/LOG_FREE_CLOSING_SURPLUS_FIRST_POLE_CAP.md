# A log-free physical first-pole cap through all closing positive surpluses

There is an absolute constant $c>0$ such that for $k\ge2$, $k\le n\le m\le2k$, $g=m-k\ge1$, the natural matching numerator is nonzero throughout
\[
                 |1-u|\le c\,\frac{g}{km},\qquad u=kz/(mn).                  \tag{1}
\]
The physical transform is nonzero on the intersection with $|u|<1$. For $m=n=k+g$ the assertion includes every $1\le g\le k$. For $n=k<m$ it includes the singly saturated rectangles tending to the square. Exact square boards have a different first-pole profile. This strengthens the logarithmic bound of [the no-U normalization](CLOSING_SURPLUS_FIRST_POLE_CAP.md) on the indicated family.

## Rational recurrence and the threshold

Use $A=n(1-u)$, $B=(n-k)/k$, $v_0=n/k$, $w_0=n(m-k)/(km)$, $v=v_0-A/k$, $w=w_0-A/k$, $W=\Re w$, and $G=1+mw_0=1+ng/k$. Here $2\le G\le2k+1$, $0<w_0\le1$ (since $n\le m\le2k$), and $0\le\beta=B/w_0\le1$. Assume $|A|\le\epsilon w_0$ for an absolute $\epsilon>0$ to be chosen small. Then $W\asymp w_0$, $|w/v|\le\gamma_0<1$ with a fixed $\gamma_0$ (use $k/m\ge1/2$ and $w/v=1-(k/m)/(1-A/n)$), and $(|w|/W)^k\le C$.

For $e$ expired U labels, $s=k-e$ U survivors, and $d\le s$ doubly live labels let $R_{e,d}$ be the normalized reverse-count value with boundary $R_{e,0}=1$. It is (2) of the no-U normalization, starting in this state: U expiries have rate $\lambda_e=Be+A(1-e/k)$ and remove a uniform remaining label, each doubly live V has rate $w$, U removal of a doubly live label supplies $w/v$, and a path pays $\exp[-\int e(t)d(t)dt/m]$. In particular $R_{0,k}=F/[H_0(v/w)^k]$. All estimates below use complex holding densities including the final unfinished holding survival. The real part of every positive-$d$ pivot is at least $dW-|A|>0$, so the rational functions have no singularity in the proposed disk. The representation by complex holding densities follows first on positive real $A$ then analytically, or by the first-event recurrence.

Put $H=1$ if $\beta<1/2$, and otherwise put
\[
       H=1+\int_0^{\log G} e^{-(1-\beta)y}dy .                            \tag{2}
\]
In both cases $1\le H\le 1+\log G\le G$. Define the integer $\ell=\min(k,\lfloor G/H\rfloor)\ge1$. We have $\ell\le G/H$ and $\ell\asymp G/H$, since $G\le2k+1$ and $G/H\ge1$. Two estimates after the first U expiry will be proved below, for $0\le d\le k-1$:
\[
 |R_{1,d}-1|\le C dH/G,\qquad
 |R_{1,d}|\le C (1+dH/G)^{-3/4}.                                      \tag{3}
\]
The constants are absolute for every sufficiently small $\epsilon$.

## Real comparisons for the two regimes

Write $\mathcal T_t$ for the marked and penalized semigroup of the count process, with $d=0$ allowed to continue U evolution conservatively. Its generator on the constant one is
\[
  h(e,d)=-ed/m-\lambda_e(d/s)(1-w/v),                                    \tag{4}
\]
with the last expression zero if $s=0$. Thus $\mathcal T_T1-1=\int_0^T\mathcal T_t h\,dt$. To bound absolute integrals, replace the independent complex V densities through time $t$ by real rate $W$ with an absolute total factor at most $(|w|/W)^k\le C$; unfinished V survivals have exactly their real comparison modulus. Conditional on the real U count history, the removed labels form a uniform sample. For a starting state $(e_i,d_i)$, $s_i=k-e_i>0$, the expected number of doubly live labels given the current U count is $d_i(s(t)/s_i)e^{-Wt}$. The analogous expectation of $(d(t)/s(t))\mathbf1_{s(t)>0}$ is at most $(d_i/s_i)e^{-Wt}$. These estimates apply to an upper bound obtained by dropping the marked factors (modulus at most one) and penalty.

When $\beta<1/2$ use real U rates $Be+|A|(1-e/k)$. For any fixed time $t$ the total absolute path measure is dominated by this real measure times $e^{q t}$, $q=|A|-\Re A\le2\epsilon w_0$, by comparison of jumps and holding survivals. Its mean count is at most $(e_i+|A|t)e^{Bt}$ using the drift $Be+|A|$. For $e_i\ge1$ this is bounded by $C(e_i+1)(1+w_0t)e^{Bt}$. With $W-B-q\ge c w_0$, integrate (4) using the preceding conditional-count bounds and $|\lambda_e|\le |A|+Be$. This gives
\[
 |R_{e_i,d_i}-1|\le C(e_i+1)\left[\frac{d_i}{mw_0}+\frac{d_i}{s_i}\right].           \tag{5}
\]
Indeed the first term uses $\int_0^\infty(1+w_0t)e^{-(W-B-q)t}dt\le C/w_0$ and the second uses the same expression times $B+|A|\le Cw_0$. To justify the infinite time limit, an unfinished doubly live label after $T$ has comparison probability at most $d_i e^{-WT}$. Alternatively the finite triangular generator has only negative-real-part pivots away from $d=0$; its normalized initial-value semigroup on the constant one therefore converges to the rational boundary solution. When $e_i=1$, $s_i=k-1$ and $G\le2k+1$, (5) proves the first part of (3). For general $e_i\ge1$, including the boundary cases, it also gives $|R_{e_i,d_i}|\le C(e_i+1)(1+d_i/G)$.

When $\beta\ge1/2$ and the process starts at $e_i\ge1$, use instead the real rates $\rho_e=\Re\lambda_e$. They are at least $Be-|A|\ge Be/2$ after reducing $\epsilon$. The absolute U-path density through every fixed time, or a stopping horizon fixed by the V clocks, is bounded by the real path measure times
\[
 \prod_{e\ge1}\sqrt{1+4|A|^2/(B^2 e^2)}\le C .                          \tag{6}
\]
Each count can jump at most once, and unfinished survivals have exactly the real comparison modulus. Real mean counts are bounded by $(e_i+|A|/B)e^{Bt}$ by the same drift. Real and imaginary parts of $A$ of either sign are allowed. In particular $|R_{e,d}|\le C$ at every $e\ge1$, using (6) and the uniform V-density factor until all V labels are extinct.

In this regime start at $(1,d_i)$ and use (4) through the deterministic time $T_0=(\log G)/W$. The conditional-count estimates and $\mathbb E e(t)\le C e^{Bt}$ bound the Duhamel integral by
\[
 C\left[\frac{d_i}{mW}+\frac{d_i}{k-1}\frac{B+|A|}{W}\right]
        \int_0^{\log G} e^{-(1-B/W)y}dy \le C d_i H/G.
\]
Indeed $|B/W-\beta|\le C\epsilon/k$ and $\log G\le\log(2k+1)$. The terminal residual relative to one after $T_0$ costs at most $C d_i e^{-WT_0}=C d_i/G$, using (6), $|R_{e,d}|\le C$ after time $T_0$, and $R_{e,0}=1$. This proves the first estimate of (3) in the second regime as well.

## Decay in the number of post-expiry V labels

For $\beta<1/2$ run the process from $(1,d)$ to time $T=c_0/W$ with a small absolute $c_0>0$. Conditional on the U path, start from the $d$ independent lifetimes $V_i$ of real rate $W$. Every label still pays at least $\min(T,V_i)/m$ in penalty, with the following interpretation when a U removal occurs first. Up to that removal $e(t)\ge1$; after removal the lost truncated cost is at most $T/m$. The removal mark $|w/v|\le\gamma_0\le e^{-T/m}$ pays for it on choosing $c_0$ small, since $mW\asymp G-1\ge1$. Thus the modulus of the complete weight through $T$ is at most $\prod_i\exp[-\min(T,V_i)/m]$. Its real V expectation is at most $e^{-c_2 d/G}$, by $1-e^{-x}\ge c x$ for $0\le x\le T/m\le1$ and $\mathbb E\min(T,V_i)=(1-e^{-WT})/W$. The modulus of the continuation is at most $C(e(T)+1)(1+d/G)$ by (5). This upper bound depends on the U count and the original $d$, so the independent V integration applies. The real U comparison through fixed $T$ has factor $e^{qT}\le C$ and $\mathbb E e(T)\le C$. This proves $|R_{1,d}|\le C(1+d/G)e^{-c_2d/G}$, which implies the second estimate in (3) with $H=1$.

For $\beta\ge1/2$ put $M=\min(k,\sqrt G)$, $T=c_0\log G/W$. The constant $c_0>0$ can be chosen absolutely so that $MT/m\le\min(1,-\log\gamma_0)$ and $M e^{-BT}\ge c_3>0$ for every allowed board; use $mW\asymp G-1$, $B/W\le2$ and $k\ge2$. Given an entire real U path, cap its count at $\hat e(t)=\min(e(t),M)$. As in the preceding paragraph, every U mark pays for any omitted portion of its label's capped penalty through $T$. Dropping all further penalties and marks therefore bounds the modulus on any realization by
\[
             \prod_{i=1}^d \exp[-m^{-1}\int_0^{\min(T,V_i)}\hat e(t)dt].
\]
Using (6) on the full U history through the extinction horizon of the initial V labels and the uniform V comparison costs at most an absolute factor. The real U path can then be continued independently beyond that horizon for the upper bound. Equivalently use a fixed horizon increasing to infinity and then take limits. The conditional V expectation of the last product is at most
\[
 \exp\left[-\frac{c_4d}{m}\int_0^T \hat e(t)e^{-Wt}dt\right],            \tag{7}
\]
by the bound $MT/m\le1$ and $1-e^{-x}\ge(1-e^{-1})x$ on $[0,1]$.

Let $J_T=\int_0^T W e^{(B-W)t}dt\asymp H$. This comparison uses the bound $|B/W-\beta|\log G=O(1)$ and the fact that truncating a decreasing integral of $e^{-(1-\beta)y}$ to a fixed fraction of its interval retains at least that fraction. Since $\log G\ge\log2$, the added one in (2) costs only a constant. By Jensen applied to the convex exponential in (7) with probability weight $We^{(B-W)t}/J_T$, it is enough to bound the real U expectation of $\exp[-s\hat e(t)e^{-Bt}]$ for $0\le t\le T$, $s=c_4 dJ_T/(mW)\asymp dH/G$.

A pure birth chain starting at one with rates $B j-|A|$ in state $j\ge1$, stopped at $k$, is stochastically dominated by the real U count since $\rho_j\ge B j-|A|$. This can be coupled using the same independent standard exponentials for the holding times in successive states. Before stopping at $k$ the lower chain has distribution $1+N$ with $N$ negative binomial of shape $p=1-|A|/B\ge3/4$ and success parameter $a=e^{-Bt}$: its probability generating function for $N$ is $[a/(1-(1-a)z)]^p$, obtained by solving the linear birth forward equations. For all $s\ge0$,
\[
      \mathbb E e^{-sa(1+N)}=e^{-sa}[a/(1-(1-a)e^{-sa})]^p
                      \le C(1+s)^{-3/4}.                                \tag{8}
\]
If $a\ge1/2$ the leading exponential suffices. If $a<1/2$ and $sa\le1$, the denominator is at least $a(1+s/4)$. In the remaining case it is bounded below by a constant and $a^p e^{-sa}\le C s^{-p}$. Clipping the chain to $M\le k$ adds at most $e^{-sMa}$ to this upper bound, and $Ma\ge c_3$ throughout the indicated times. This proves (8) for $\hat e$, and integration of the time average gives the second half of (3).

## Completing the first-event sum

Starting with $e=0$ and $d_i\le k$ doubly live labels, there is no penalty before the first U event. With $d$ V survivors at that time, the continuation is
\[
          K_d=(1-d/k)R_{1,d}+(d/k)(w/v)R_{1,d-1},\qquad K_0=1,
\]
where an absent state $R_{1,k}$ has coefficient zero. Equation (3), $G\le2k+1$, and the uniform bound on $|w/v|$ give $|K_d-1|\le C dH/G$ and $|K_d|\le C(1+dH/G)^{-3/4}$ when $d\ge1$. For $R_{0,\ell}-1$ the no-U contributions cancel against the constant-one expectation. Integrate $K_d-1$ at the first U event using the complex density $A e^{-At}dt$ and the V comparison. Its real survivor mean is $\ell e^{-Wt}$. Thus
\[
                   |R_{0,\ell}-1|\le C (|A|/W)\ell H/G\le C |A|/w_0 .        \tag{9}
\]

Start now from the physical state $(0,k)$. The contribution when no U event occurs before V count reaches $\ell$ equals $P_\ell R_{0,\ell}$ with
\[
          P_\ell=\prod_{j=\ell+1}^k\frac{jw}{A+jw}.
\]
This is the exact Laplace transform of the time of the corresponding V order statistic; the remaining labels are uniform and their residual lifetimes are memoryless. For $\ell=k$ the product equals one. Otherwise its modulus is comparable to $(k/\ell)^{-\Re(A/w)}$, by summing the logarithmic expansion as in the no-U proof. The complementary contribution has the first U event at $d>\ell$, with modulus of its continuation bounded by $C(1+d/\ell)^{-3/4}$. For $d\ge1$ and $\xi=\Re A/W$, $|\xi|<1/4$, the real comparison integral is exactly
\[
 \int_0^\infty e^{-(\Re A)t}\binom kd(e^{-Wt})^d(1-e^{-Wt})^{k-d}dt
  =\frac1W\frac{\Gamma(k+1)\Gamma(d+\xi)}{\Gamma(k+1+\xi)\Gamma(d+1)}
  \le \frac C W k^{-\xi}d^{\xi-1}.
\]
The bound follows from the Gamma recurrence and the uniformly summable quadratic remainders in $\log(1+\xi/j)$. As $|\xi-\Re(A/w)|\le C\epsilon^2/k$, normalization by $|P_\ell|$ costs only a constant in the disparate powers. Summing gives
\[
 \frac{|R_{0,k}-P_\ell R_{0,\ell}|}{|P_\ell|}
 \le C\frac{|A|}{w_0}\sum_{d>\ell}\frac1d(d/\ell)^{\xi}(1+d/\ell)^{-3/4}
 \le C' |A|/w_0 .
\]
The last estimate is uniform since $\xi\le1/4$. All decompositions are valid by finite exponential holding integration and analytic continuation on slightly smaller disks as in the no-U proof. Combining with (9) gives $|R_{0,k}/P_\ell-1|\le C'' |A|/w_0$. Taking $\epsilon$ absolutely small proves nonvanishing. The $d=0$ poles of $H_0$ cancel against their natural denominator factors and all other pivots have positive real part, so the conclusion is for the full natural numerator including $u=1$. Since $w_0/n=g/(km)$ this is (1).
