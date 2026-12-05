# Poisson edge for a macroscopic longer surplus and a vanishing shorter surplus fraction

Let $k\to\infty$, $m=k+g\ge n=k+h$, $h=o(k)$ and $g/k\to\rho\in(0,\infty]$. Use the same exact coordinates and reverse normalization as the [vanishing-ratio edge theorem](VANISHING_RATIO_GROWING_SURPLUS_EDGE_LIMIT.md),
\[
 w_0=ng/(km),\quad K=mw_0,\quad \beta_k=h/(kw_0),\quad
 A=n(1-u),\quad w=w_0-A/k,\quad a=A/w,\quad v=n/k-A/k,\quad R_k=F/[H_0(v/w)^k].
\]
Then, locally uniformly on $\Re a>-1/2$, with all fixed derivatives,
\[
 R_k(a)\longrightarrow \exp(a L_\rho),\qquad
 L_\rho=\int_0^1\left[\left(1-\frac{x}{1+\rho}\right)e^{-x/\rho}-1\right]\frac{dx}{x}.        \tag{1}
\]
For $\rho=\infty$, $L_\infty=0$. Both strictly positive and identically zero shorter surpluses are included. For a fixed positive $\rho$, this also gives the limit of pole-normalized derivatives.

## Real Poisson limit

We have $\beta_k\to0$, $K/k\to\rho$, $w_0\to\rho/(1+\rho)$, with the last limit interpreted as one for $\rho=\infty$. Start the normalized U clock process at $e=0$ expired and $d=k$ double-live labels. Fix real $a>0$. In V-rate-one time the U count jumps at rate $\lambda_e=\beta_k e+a[1-(1-\beta_k)e/k]$, until it reaches $k$. The mark for a double hit is $p=w/v\to\rho/(1+\rho)$, and the continuous penalty is $\exp[-\kappa\int e(t)d(t)dt]$, $\kappa=(1+a/k)/K$. For large $k$ the mark lies in $[0,1]$.

On each bounded interval $[0,T]$ the U count tends to a rate-$a$ Poisson process. Indeed its holding rates tend to $a$ at every fixed count and are bounded above by $a+\beta_k e$; common exponential holding variables give convergence on the interval, using nonexplosion of the limiting process. Use the U permutation as the initial labeling, so the V lifetimes $V_1,V_2,\ldots$ of the successively removed labels are iid unit exponentials independent of U times $T_j$. On $[0,T]$, the fraction $d(t)/k$ tends uniformly in probability to $e^{-t}$ by the empirical survivor function and the bound $e(T)/k$ for the removed-label fraction. The hit at $T_j$ tests the single event $V_j>T_j$. Thus convergence of the times and the continuous V laws give the limiting finite-time product, with the continuous penalty using $e^{-t}$ in place of $d(t)/k$. This convergence in distribution gives convergence of the expectations because the weights lie in $[0,1]$.

The omitted tail after $T$ has expected cost $O_a(e^{-T/2})$ uniformly for large $k$. To see this, the mean U count starting at zero and its expected jump intensity are both bounded by $C_a e^{t/2}$, for instance by $\lambda_e\le a+e/4$ eventually. Conditional on the U count path the expected double-live fraction of all $k$ labels is at most $e^{-t}$, and the probability that the next predetermined U removal hits a still-live V is $e^{-t}$. The expected tail penalty exponent is at most $C_a(k/K)\int_T^\infty e^{-t/2}dt$, and the expected number of tail hits is at most $C_a\int_T^\infty e^{-t/2}dt$. The same bounds hold for the limiting Poisson process. Sending $T\to\infty$ now gives the full limiting expectation. A Poisson event at $T_j$ contributes $e^{-e^{-T_j}/\rho}$ to the continuous penalty since $\int_{T_j}^\infty e^{-t}dt=e^{-T_j}$. Integration of that event's independent V mark gives $1-e^{-T_j}/(1+\rho)$. The Poisson product expectation is therefore (1), by the change of variables $x=e^{-t}$. Its integrand divided by $x$ is bounded near zero.

## Complex compactness in the Poisson regime

Fix a compact $D\subset\{\Re a>-1/2\}$. Equations (2) and (3) of the vanishing-ratio theorem still give the stationary recursion and the Newton coefficient recurrence at the present parameters. Here $k/K$ is bounded above, $K\to\infty$, and $|p|\le1$ for large $k$ on $D$. For the last inequality, write $p=1-z$ with $z=(k/m)/(1-A/n)$. Since $A=a w_0/(1+a/k)=O_D(1)$, the factor $z/(k/m)$ tends to one uniformly on $D$; as $0<k/m\le1$ this gives $|z|^2\le 2\Re z$. We retain $e|\Im\kappa|\le C_D/K$ and the strictly positive uniform diagonal difference (5) in that proof.

For precision, replace its factor $k/K$ everywhere in the coefficient and defect bounds (4), (6), (7) by $U=\max(1,k/K)$, bounded here. The source bounds use only $|\lambda_e|\le C_D+\beta_k e$, $|p-1|\le2$, and $|\kappa|e(s-j+1)\le C_D Ue$. Thus the same induction bounds $|B_{e,j}|\le C_{D,j}U^j(b+e)^j$ at each fixed degree. With $J>\sup_D(|a|-\Re a)+2$, $r=J+1$, the unique residual degree $r$ costs at most $C_D U^r(b+e)^r(d)_r/(s)_r$. The real U path comparison has unchanged density cost at most $e^{t\sup_D(|a|-\Re a)}$. The real birth moment drift and the conditional factorial survivor factor $e^{-rt}$ are unchanged. Consequently bound (7) applies with $U$ in place of $k/K$. At $e=0$, $s=d=k$, every factorial ratio equals one, so the full Newton polynomial and its integrated remainder are bounded uniformly on $D$. No high-$d$ decay estimate is needed. The finite pivots are regular on $D$ at large rank as before. Local boundedness, the positive-axis calculation and the identity theorem prove (1), including convergence of derivatives.

## Physical consequence over all boards with diverging longer surplus

For every fixed $M<\infty$ there is $G(M)<\infty$ such that every integer board with $g=\max(m,n)-k\ge G(M)$ has a zero-free physical transform throughout
\[
             |u|<1,\qquad |1-u|\le M\frac{1+g}{k(k+g)}.                    \tag{2}
\]
The rank and shorter surplus are unrestricted.

Suppose otherwise and pass to a contradictory sequence with $g\to\infty$, orienting $m=k+g$. Bounded ranks are covered by the [uniform full-disk long-side threshold](UNIFORM_NEAR_LINEAR_FULL_DISK.md), since $m\to\infty$. Otherwise take $k\to\infty$ and pass to a subsequence for $g/k$ in the extended nonnegative real axis. If $g/k\to0$, (2) follows directly from the all-ratio corollary of the vanishing-ratio theorem, since $(1+g)/[k(k+g)]\sim g/k^2$. If $g/k\to\rho>0$ (possibly infinite), pass to a further subsequence for $h/k$. A positive or infinite limit of $h/k$ is covered by the [uniform nonsaturated fixed cap](UNIFORM_NONSATURATED_FIRST_POLE_CAP.md), as (2) has radius $O_M(1/k)$. At $h/k\to0$ apply (1): on the cap, $|A/w_0|\le M(1+g)/g$ and $\Re(A/w_0)>0$, hence $a=(A/w_0)/(1-A/(kw_0))$ stays in a common compact subset of $\Re a>-1/2$. Its limiting exponential has no zeros. The no-death factor and $(v/w)^k$ have no zero or pole there in the open physical disk. This excludes all counterexample sequences.
