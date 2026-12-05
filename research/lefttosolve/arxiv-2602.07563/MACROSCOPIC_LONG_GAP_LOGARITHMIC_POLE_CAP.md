# A growing inverse-rank cap uniform down to shorter-side saturation

For every $\epsilon>0$ there is $c_\epsilon>0$ such that for every integer board $m\ge n\ge k$ with $m\ge(1+\epsilon)k$, the physical matching transform has no zero on
\[
                  |u|<1,\qquad |1-u|\le c_\epsilon\frac{[\log(2k)]^{1/7}}{k}.                \tag{1}
\]
The shorter surplus is unrestricted. The case left open by the fixed caps for exactly saturated and uniformly nonsaturated boards has $0<n-k=o(k)$. The proof gives an analytic approximation to the literal normalized physical transform on the window (1).

Use the parameters $g=m-k$, $h=n-k$, $w_0=ng/(km)$, $K=mw_0$, $A=n(1-u)$, $w=w_0-A/k$, $a=A/w$, $v=n/k-A/k$, $p=w/v$, $\beta=h/(kw_0)$. Set $\xi=k/K$, $\tau=k/m$ and assume for now that $0\le\beta\le1/4$. Then $n/k\le4/3$, $w_0$ is bounded above and below away from zero in terms of $\epsilon$, and $\xi\le1/\epsilon$. Use $R_k=F/[H_0(v/w)^k]$ from the [macroscopic Poisson edge](MACROSCOPIC_LONG_GAP_POISSON_EDGE.md). We approximate $R_k(a)$ by $e^{aL}$ with
\[
 G(t)=(1-\tau e^{-t})e^{-\xi e^{-t}},\qquad
 L=-\beta^{-1}\log\left(1+\beta\int_0^\infty e^{\beta t}(1-G(t))dt\right).                \tag{2}
\]
At $\beta=0$ use $L=-\int_0^\infty(1-G(t))dt$. Since $1-G(t)\le(\tau+\xi)e^{-t}$, we have $-C_\epsilon\le L\le0$ throughout.

## A real approximation with uniform polynomial accuracy

Uniformly for real $1\le a\le2$,
\[
                          |R_k(a)-e^{aL}|\le C_\epsilon k^{-1/16}.                          \tag{3}
\]
In V-rate-one time let $e$ start at zero and $d$ at $k$. The finite U jump rate is $\lambda_e=a+\beta e-(1-\beta)ae/k$ before saturation, the penalty coefficient is $\kappa=(1+a/k)/K$, and $p=1-\tau/(1-A/n)$. Compare to an infinite count $N$ started at zero with rate $a+\beta N$. For all these parameters $\mathbb E N(t)\le C e^{t/2}$, $\mathbb E N(t)^2\le C e^t$. Indeed the moment derivatives before localization are $a+\beta\mathbb E N$ and $2\beta\mathbb E N^2+(2a+\beta)\mathbb E N+a$; linear birth is nonexplosive and the same inequalities hold for the stopped chains. The finite count is stochastically dominated by this chain by common jumps and additional births in the faster chain. Use $T=\log k/8$. Until counts disagree or the finite chain reaches $k$, the instantaneous discrepancy rate is at most $2N/k$. The probability of discrepancy up to $T$, including reaching the cap, is consequently at most $C[(1/k)\int_0^T e^{t/2}dt+e^{T/2}/k]$ by Markov's inequality and the common-rate coupling.

The expected cost of omitting the tail after $T$ is at most $C_\epsilon e^{-T/2}$ in the finite representation: conditional on the independent real U path, the expected double-live fraction of all labels is at most $e^{-t}$ and the probability of a live V at the next U removal at time $t$ equals $e^{-t}$. The expected omitted penalty exponent is at most $C_\epsilon\int_T^\infty e^{-t/2}dt$, and the expected number of omitted hits has the same bound. This uses $0\le p\le1$ for these parameters at large $k$. For the infinite comparison use a fresh independent V label at each removal and the deterministic penalty integrand $\xi N(t)e^{-t}$. The same estimates apply there.

On $[0,T]$, given the finite U path, the expected difference between $d(t)/k$ and $e^{-t}$ in absolute value is at most $e(t)/k+1/(2\sqrt k)$ by deleting expired U labels from the full binomial V count. Replacing $\kappa e(t)d(t)$ by $\xi e(t)e^{-t}$ in the negative real exponential therefore costs at most
\[
 C_\epsilon\int_0^T\left[e^t/k+e^{t/2}/\sqrt{k}+e^{t/2}/k\right]dt .
\]
Replacing $p$ by $1-\tau$ in the product over U removals costs at most $C_\epsilon\mathbb E N(T)/k$, since $A=O_\epsilon(1)$. Label the V lifetimes by the U removal order; they are iid and independent of all holding times, so the marks agree on coupled U histories. Every real weight in the comparisons lies in $[0,1]$. The finite-interval errors and the two tails are $O_\epsilon(k^{-1/16})$.

In the infinite comparison each event at time $r$ contributes the penalty $e^{-\xi e^{-r}}$ and expected mark $1-\tau e^{-r}$, independently over the V labels. The expected product of $G(r)$ over all events equals $e^{aL}$. Indeed on a finite time interval of length $S$ the joint density of the ordered event times $r_j$ of a count $l$ is $e^{-aS}\prod_{j=0}^{l-1}(a+\beta j)\exp[-\beta\sum_j(S-r_j)]$. Integrating the product and summing the binomial series gives $[1+\beta\int_0^S e^{\beta t}(1-G(t))dt]^{-a/\beta}$, including the Poisson exponential formula by continuity at $\beta=0$. Letting $S\to\infty$ proves (3).

## Complex bounds for a growing band

In the bounds of this section fix an absolute $D_0\ge10$; its size will be chosen in the last section. For $M\ge4$ there is a sufficiently small $b_1=b_1(D_0)>0$ such that, with $d_0=b_1/(4M^2)$,
\[
 |a|\le D_0M+1,\quad \Re a\ge-d_0
 \quad\Longrightarrow\quad
               \log^+ |R_k(a)|\le C_\epsilon M^3.                           \tag{4}
\]
It is enough here and below that $k\ge C_\epsilon(1+M)^5$. In this band $\Re\kappa\ge1/(2K)$ and $|p|\le1$ for large $k$: the factor $z=1-p=\tau/(1-A/n)$ satisfies $z/\tau=1+O_\epsilon(M/k)$, giving $|z|^2\le2\Re z$. Every positive-double-count pivot in the [Newton recursion](VANISHING_RATIO_GROWING_SURPLUS_EDGE_LIMIT.md) has strictly positive real part, so $R_k$ is holomorphic.

If $\beta\le b_1/M^2$, use the degree truncation estimates (3)–(7) of that proof, with these explicit constants. Take an integer $J$ between $2(D_0M+1)+3$ and $2(D_0M+1)+5$, $r=J+1$, and choose $b=C_{D_0}M^3$ as the moment shift. For $1\le j\le J$ the pivot gain
\[
                   |\lambda_e+j(1+\kappa e)|-|\lambda_e|\ge c_{D_0}/M
\]
holds uniformly. Before the small imaginary addition $j e\Im\kappa$, the gain is bounded below by $j(2x+j)/[|x+j+iy|+|x+iy|]$ for $x=\Re\lambda_e\ge-1/4$, $|y|\le D_0M+1$. This is at least $c_{D_0}/M$, by separating $x\le D_0M+J+2$ and its complement. The nonnegative real addition $j e\Re\kappa$ only improves it, and $j e|\Im\kappa|\le C_\epsilon M^2/k$ is absorbed. Also $(b+e+1)^j-(b+e)^j\le2j(b+e)^{j-1}$. Thus the cost of advancing the comparison sequence is at most $2J[\beta+(D_0M+1)/b](b+e)^j$, less than half the pivot gain times $(b+e)^j$ by choosing $b_1$ small and $C_{D_0}$ large. For the same reason the real comparison drift of $(b+e)^r$ is at most $(b+e)^r$.

In the coefficient recursion, the absolute inhomogeneous term is at most $C_\epsilon M(b+e)^j$ times the preceding coefficient constant, since $|\lambda_e|\le D_0M+1+\beta e$, $|1-p|\le2$, $|\kappa|e(k-e-j+1)\le C_\epsilon e$, and $(1+1/b)^J\le2$. Absorbing this cost with the remaining pivot gain gives $|B_{e,j}|\le(C_\epsilon M^2)^j(b+e)^j$. At $e=0$, $s=d=k$, the factorial survivor ratios equal one. The truncated polynomial costs at most $\sum_{j\le J}(C_\epsilon M^2b)^j/j!$. The single residual degree $r$ costs at most $(C_\epsilon M^2 b)^r$ after integration, by the real birth drift and the factorial survivor $e^{-rt}$ against the finite density comparison factor $\exp[t(|a|-\Re a)]$. Indeed $r>\sup(|a|-\Re a)+2$ on the band. Both bounds have logarithm $O_\epsilon(M\log(2M))$, proving (4) in this case.

If $\beta>b_1/M^2$, then at $e\ge1$ the post-first real comparison rate $\Re\lambda_e\ge\beta e-d_0\ge 3\beta e/4$. Along the full count path the total complex density factor, including the last survival, is bounded by
\[
               \prod_{e\ge1}\sqrt{1+[C_{D_0} M/(\beta e)]^2}\le e^{C_{D_0}M/\beta}.
\]
Compare the logarithm sum with the integral of its decreasing summand on $(0,\infty)$. For the real chain starting at $e_i=1$, $\mathbb E e(t)\le(1+C_{D_0}M/\beta)e^{\beta t}$. As in the asymmetric-edge proof, integrate the generator applied to one, whose modulus is at most $|\kappa|e d+|\lambda_e||1-p|d/(k-e)$, with zero terms at the boundary. Conditional on counts the mean surviving double fraction among the remaining U labels is at most $[d_i/(k-1)]e^{-t}$. Since $|\kappa|k\le C_\epsilon$, $\beta\le1/4$, and $|\lambda_e|\le D_0M+1+\beta e$, this proves
\[
                 |R_{1,d_i}-1|\le e^{C_\epsilon M^3}d_i/k .
\]
This uses Duhamel with the positive-real-part pivots on functions with zero boundary at $d=0$. The same bound holds for the first-U continuations $C_d=(1-d/k)R_{1,d}+(d/k)pR_{1,d-1}$, $C_0=1$. Before the first U jump there is no running penalty, so $R_k-1$ is the integral of $a e^{-at}\mathbb E(C_{D_k(t)}-1)$ with $D_k(t)$ binomial of mean $k e^{-t}$. It first holds for $\Re a>0$ and extends by the displayed bounds to the stated band (or by the rational first-U formula). Its absolute value is at most $|a| e^{C_\epsilon M^3}/(1+\Re a)$, which proves (4).

## Propagation of the real bound to the physical cap

In the half-disk $\Re z>-d_0$, $|z+d_0|<D_0M$, slit along $[1,2]$, use the harmonic function
\[
 H(z)=\int_1^2\log\left|\frac{z+t+2d_0}{z-t}\right|dt .
\]
It vanishes on the vertical edge, and is uniformly bounded above on the slit, including its endpoints, because the logarithmic singularity is integrable. Its integrand is $\tfrac12\log(1+4(t+d_0)(\Re z+d_0)/|z-t|^2)$. The elementary inequalities $s/(1+s)\le\log(1+s)\le s$ imply
\[
 H(z)\ge c(\Re z+d_0)/(1+|z|)^2,\qquad
 H(z)\le C(\Re z+d_0)/(D_0 M)^2 \quad\text{on the semicircle}.
\]
Choose $D_0$ sufficiently large, absolute. Subtraction of $C(\Re z+d_0)/(D_0M)^2$ from $H$ gives a harmonic $H_*$ that is nonpositive on the outer boundary, at most an absolute $C_1$ on the slit, and at least $c d_0/M^2$ whenever $|z|\le M$, $\Re z\ge-d_0/2$. By (3)–(4) and boundedness of $L$, the maximum principle applied to $\log|R_k(z)-e^{zL}|$ with harmonic majorant $C_\epsilon M^3-(\log k)H_*/(32C_1)$ yields, including the slit by (3),
\[
 \log|R_k(a)-e^{aL}|\le C_\epsilon M^3-c(\log k)/M^4,
               \qquad |a|\le M,\quad \Re a\ge-d_0/2 .                    \tag{5}
\]
The majorant dominates the outer band bound and is at least $-(\log k)/32$ on the slit, as required for large $k$. Zeros of the error allow the usual subharmonic interpretation.

Take $M=c'_{\epsilon}(\log k)^{1/7}$ for sufficiently small $c'_{\epsilon}$ and large $k$. The right side of (5) is then less than $-C_\epsilon M-1$, while $|e^{aL}|\ge e^{-C_\epsilon M}$. On a physical cap of the form (1), $|A/w_0|=(km/g)|1-u|\le M/2$ after choosing its constant small enough, and $\Re(A/w_0)>0$. Consequently $a=(A/w_0)/(1-A/(kw_0))$ satisfies $|a|\le M$, $\Re a\ge-O(M^2/k)\ge-d_0/2$. This proves nonvanishing of $R_k$ and hence of the physical transform on (1).

If $\beta>1/4$, then $h/n=\beta g/m\ge\epsilon/[4(1+\epsilon)]$, so the [uniform nonsaturated fixed cap](UNIFORM_NONSATURATED_FIRST_POLE_CAP.md) includes (1) for large $k$. Finally bounded ranks are covered by the [all-board first-pole cap](ALL_BOARD_FIRST_POLE_SCALE.md) upon decreasing $c_\epsilon$, since $(1+g)/[k(k+g)]\ge\epsilon/[(1+\epsilon)k]$. This establishes (1) for every rank.
