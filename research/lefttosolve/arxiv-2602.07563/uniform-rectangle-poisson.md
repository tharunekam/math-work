# The sufficient dimension threshold is subquadratic

For each fixed $c>0$, there is $k_0(c)$ such that the full matching disk is zero-free whenever $k\ge k_0(c)$ and $\max(m,n)\ge c k^2$, uniformly across the shorter dimension. Equivalently, the largest possible longer dimension among counterexamples of rank $k$, with the empty maximum taken as zero, is $o(k^2)$. This qualitative improvement on the [explicit quadratic cutoff](uniform-quadratic-rectangles.md) does not provide an effective $k_0$ or settle dimensions of order $k$.

Hereafter $m$ is the long dimension, $u=kz/(mn)$, $\theta=k/m$, and $\lambda=k^2/m$. The stronger analytic assertion, for each finite $A$, is
\[
 \sup_{m,n\ge k,\ \lambda\le A,\ |u|<1}
 \left|F_{k,m,n}(mn\,u/k)/H_k(u)-\exp(k q_{k,1}(u))\right|\longrightarrow0 .
\tag{1}
\]
Here $H_k$ is the nonzero no-death contribution and $q_{j,d}$ is the binomial-normalized death count in the preceding proof. In particular the complex exponential in (1) is bounded away from zero by a positive constant depending only on $A$. The approximation concerns the generating polynomial in the death counts at its evaluation point; for complex parameters its effective Poisson parameter need not be positive or real.

## Uniform estimates and the regular macroscopic stages

Use $a_j=nj/[k(n-k+j)]$, $x_j=1-a_ju$, and write $v_{j,d}=q_{j,d}/\theta^d$. The preceding translation argument gives $|v_{j,d}|\le 7^d$ once $\theta\le 1/30$, without using the final geometric summation or assuming $\lambda\le 1/10$. The centered moments at any center of bounded normalized modulus have exponential bounds of the same form. The exact recurrence is
\[
 (1+d\gamma_j)v_{j,d}=(1-d/j)v_{j-1,d}
               +\frac{d}{k x_j}v_{j,d-1},\qquad
 \gamma_j=\frac{a_j u/j-1/m}{x_j}.
\tag{2}
\]
Its diagonal multiplier $A_{j,d}=(1-d/j)/(1+d\gamma_j)$ satisfies
\[
 |A_{j,d}|\le 1-\frac{d}{3j}
\tag{3}
\]
for $\theta\le1/30$ and $d\le j$. Indeed the denominator bound in the earlier proof is $E\ge1-d/j+(1/2-\theta)d/j$, where $E\le1$. The difference between 1 and $(1-d/j)/E$ is therefore at least $(1/2-\theta)d/j$.

Consider an arbitrary sequence with $k\to\infty$. Extract a subsequence on which $\lambda\to\lambda_0\in[0,A]$, $k/n\to\xi\in[0,1]$, and $u\to v$ in the closed disk. At stage $j/k\to s\in(0,1)$ the coefficient $x_j$ tends to
\[
 x(s)=1-\frac{s v}{1-\xi+\xi s}.
\]
Unless $(\xi,v)=(1,1)$, this never vanishes on $0<s<1$. On every closed subinterval of this interval the grid functions $v_{j,d}$ are uniformly bounded and have increments $O_d(1/k)$ for fixed $d$, directly from (2). For a subsequence, their linear interpolants converge locally uniformly, simultaneously at every fixed degree, to bounded functions $V_d$. This follows by equicontinuity and diagonal extraction. Summing (2) on a compact interval and taking Riemann sums proves
\[
 V_d'(s)=\frac{d}{x(s)}\left[V_{d-1}(s)-\frac{V_d(s)}{s}\right],\qquad V_0=1.
\tag{4}
\]
In deriving (4), $k/m=\theta\to0$, and $1+a(s)v/x(s)=1/x(s)$. Put $f=V_1$. Then $V_d=f^d$ for every fixed $d$. Inductively their difference solves the homogeneous equation $D'_d=-d D_d/(s x(s))$. The bound $\Re(1/x(s))\ge1/2$ implies $|D_d(s)|\le(s_0/s)^{d/2}|D_d(s_0)|$; send $s_0\downarrow0$. This argument also gives uniqueness of the bounded degree-one solution, without an assumption on the microscopic initial stages.

If $v\ne1$, then $x_j$ is bounded away from zero up to the endpoint on any macroscopic tail, because the segment $[0,1]v$ omits 1. The preceding compact estimates extend to $s=1$, giving $v_{k,d}\to f(1)^d$.

## Terminal singularity with a nonsaturated limiting aspect

Suppose $\xi<1$ and $v=1$. Now $x(s)=(1-\xi)(1-s)/(1-\xi+\xi s)>0$. Equation (4) at degree one becomes $f'=(s-f)/(sx(s))$. Its bounded solution satisfies $f(s)\to1$ as $s\uparrow1$: for fixed $s_0<1$, the coefficient of its value at $s_0$ is $\exp[-\int_{s_0}^s dt/(t x(t))]$, tending to zero. The forcing average on $[s_0,s]$ lies between $s_0$ and 1 times its mass. Sending $s_0\uparrow1$ proves the claim, including if the initial value is complex.

Use normalized centers $P_j=p_j/\theta$, with $p_j$ from the large-parameter binomial translation proof. On this subsequence $|u|\ge2/3$ eventually. Uniformly, $|P_j|=O(1)$ and $|P_j-P_{j-1}|=O(1/k)$. For $j/k\to s$, $P_j\to 1-\xi+\xi s$; in particular $P_k\to1$. Write $w_{j,d}$ for the degree-$d$ binomial translation of $v_{j,\bullet}$ by $-P_j$. At $j_0=\lfloor(1-\delta)k\rfloor$ it tends to $[f(1-\delta)-(1-\xi+\xi(1-\delta))]^d$ for every fixed $d\ge1$.

The exact centered recursion (3) of the previous proof, now with normalized $P_j$, gives on $j\ge k/2$
\[
 |w_{j,d}|\le |w_{j-1,d}|+O_d(1/k).
\tag{5}
\]
Indeed translation of the old center changes degree $d$ by $O_d(1/k)$, since the lower moments are bounded. Its main coefficient has modulus at most one by (3); the lower-degree contribution has coefficient $O_d(1/k)$ since $|(1+d\gamma_j)^{-1}|\le 1+O_d(1/k)$. Sending first $k\to\infty$ and then $\delta\downarrow0$ shows $w_{k,d}\to0$ for $d\ge1$, hence $v_{k,d}\to1$.

## Joint saturation and approach to the pole

Finally let $\xi=v=1$. Then $x_j\to0$ uniformly on $j\ge\delta k$ for each fixed $\delta>0$, so (4) is inapplicable there. Equation (2) at degree one instead has the exact form
\[
 r_j=A_j r_{j-1}+(1-A_j)h_j,\quad r_j=v_{j,1},\quad
 h_j=\frac{j/k}{1-j/m},\quad
 \frac{A_j}{1-A_j}=G_j=\frac{(j-1)x_j}{1-j/m}.
\tag{6}
\]
Here $A_j=A_{j,1}$. On every such macroscopic tail,
\[
 \sup |G_j|=o(k),\quad \sup|\Delta G_j|=o(1),\quad
 |\Delta h_j|=O(1/k),\quad|\Delta^2 h_j|=O(1/k^2).
\]
For the second bound, the exact difference of $a_j$ is $n(n-k)/[k(n-k+j)(n-k+j-1)]$, so $j|\Delta a_j|=o(1)$ there. The remaining derivative estimates follow immediately from (6).

The sequence $h_j^*=h_j-G_j\Delta h_j$ differs uniformly from $h_j$ by $o(1)$ on this tail. Substitution in (6) gives its exact one-step defect $A_j[G_j\Delta h_j-G_{j-1}\Delta h_{j-1}]$, of modulus $o(1/k)$. Fix $s_0>0$ and start the recursion at $\lfloor\delta k\rfloor$ for $0<\delta<s_0/2$. The initial difference is bounded by an absolute constant (also $|G_j|=O(k)$ and $|\Delta h_j|=O(1/k)$ globally). By (3), its propagated magnitude on $j\ge s_0 k$ is at most $C(\delta/s_0)^{1/3}$. The sum of all one-step defects tends to zero for fixed $\delta$. Thus $r_j-h_j\to0$ uniformly on every macroscopic tail after sending $\delta\downarrow0$. Since both $h_j$ and $P_j$ converge uniformly there to $j/k$, we have $w_{j,1}\to0$.

Suppose now every centered degree from 1 through $d-1$ tends to zero on all macroscopic tails, where $d\ge2$. Translating the previous degree $d$ to the new center gives $w_{j-1,d}+o(1/k)$ uniformly on a fixed tail: the linear correction is $O(1/k)w_{j-1,d-1}$ and all remaining corrections are $O_d(1/k^2)$. The translated degree $d-1$ tends to zero. The exact row identity therefore gives $w_{j,d}=A_{j,d}w_{j-1,d}+o(1/k)$. The same propagation of bounded initial values with (3), now with exponent $d/3$, proves the induction. In particular $v_{k,d}\to1$ for each fixed $d$.

## The exponential limit

In every possible subsequence there is a further subsequence on which $v_{k,d}\to f_*^d$ at all fixed degrees, where $f_*$ is the degree-one limit above. The actual no-death normalized sum equals $\sum_{d=0}^k \binom{k}{d}\theta^d v_{k,d}$. Its summands have modulus at most $(7A)^d/d!$, including all three endpoint regimes. Dominated convergence gives $\exp(\lambda_0 f_*)$, which is also the limit of $\exp(kq_{k,1})$. This proves (1) by the subsequence criterion. Finally $|k q_{k,1}|\le7A$ gives the positive lower bound $e^{-7A}$ for the comparison exponential. Transposition covers either longer dimension.
