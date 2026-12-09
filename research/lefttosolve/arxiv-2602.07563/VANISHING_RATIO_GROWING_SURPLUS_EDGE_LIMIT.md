# The growing first-pole edge at vanishing surplus ratio

Let $m=k+g$, $n=k+h$, $0\le h\le g$, $g\to\infty$, $g=o(k)$, and $h/g\to0$. Use the reverse normalization of the [asymmetric edge theorem](ASYMMETRIC_GROWING_SURPLUS_EDGE_LIMIT.md),
\[
 w_0=ng/(km),\quad K=m w_0=ng/k,\quad \beta_k=h/(k w_0),\quad
 A=n(1-u),\quad w=w_0-A/k,\quad a=A/w,\quad v=n/k-A/k,
 \qquad R_k=F/[H_0(v/w)^k].
\]
Then, locally uniformly on $\Re a>-1/2$, with all fixed derivatives,
\[
                          (k/K)^a R_k(a)\ \longrightarrow\ e^{-\gamma_E a}.       \tag{1}
\]
This includes strictly positive shorter surpluses of arbitrary growth satisfying the ratio condition.

Consequently, for **every** sequence with $0\le h\le g$, $g\to\infty$ and $g=o(k)$, and every fixed $M<\infty$, the physical transform is eventually zero-free on $|u|<1$, $|1-u|\le M g/k^2$. Indeed $0\le\beta_k\le1$ and $\beta_k=(h/g)(m/n)$. For a limit point in $(0,1)$ invoke the asymmetric theorem; for limit point one use the [nearly equal edge theorem](NEARLY_EQUAL_GROWING_SURPLUS_EDGE_LIMIT.md); for limit point zero apply (1). On each such cap $A/w_0=O_M(1)$ with nonnegative real part and $a=(A/w_0)/(1-A/(kw_0))$, so $\Re a\ge-O_M(1/k)$. The normalizing factor has neither poles nor zeros in the open physical disk on these caps at large rank, by its no-death product and $w=w_0/(1+a/k)$, $v=n/k+O_M(w_0/k)$. The subsequence argument applies equally if the ratio has no limit.

## The finite difference equations

Fix compact $D\subset\{\Re a>-1/2\}$. All estimates below hold uniformly on $D$ for sufficiently large $k$. Now $K\to\infty$, $K/k\to0$, and $\beta_k\to0$. Use time units in which each initially live V label has an independent rate-one expiry clock. At $e$ U expiries let $s=k-e$ and $d\le s$ be the number of double-live labels. The reverse recursion from the asymmetric theorem is
\[
 [\lambda_e+d(1+\kappa e)]R_{e,d}
 =\lambda_e[(1-d/s)R_{e+1,d}+(d/s)pR_{e+1,d-1}]+dR_{e,d-1},                 \tag{2}
\]
where
\[
 \lambda_e=\beta_k e+a f_e,\quad f_e=1-(1-\beta_k)e/k,\quad
 \kappa=(1+a/k)/K,\quad p=w/v.
\]
Here $R_{e,0}=1$, $R_k=R_{0,k}$, and each zero-coefficient exterior term is omitted. The same recursion at $e=0$ is used only in the final threshold argument. For positive $d$ the diagonal has real part at least $d+\min(0,\inf_D\Re a)>0$. Also $|p|\le C_D K/k$, $\Re\kappa\ge1/(2K)$ and $e|\Im\kappa|\le C_D/K$.

Write $(x)_j=x(x-1)\cdots(x-j+1)$ with $(x)_0=1$. Expand $R_{e,d}=\sum_{j\le d}\binom d j Q_{e,j}$ and set $B_{e,j}=(s)_j Q_{e,j}$ for $j\le s$, extending by zero at $j>s$. Then $B_{e,0}=1$ and
\[
 [\lambda_e+j(1+\kappa e)]B_{e,j}
 =\lambda_e B_{e+1,j}
 +j[\lambda_e(p-1)B_{e+1,j-1}-\kappa e(s-j+1)B_{e,j-1}] .                 \tag{3}
\]
Indeed the degree-$j$ binomial coefficients of $d R_{e,d}$ and $dR_{e,d-1}$ are respectively $j(Q_{e,j}+Q_{e,j-1})$ and $jQ_{e,j-1}$. The U transition contributes $(1-j/s)Q_{e+1,j}+(p-1)(j/s)Q_{e+1,j-1}$ before multiplication by $(s)_j$. At $j=s$ the exterior coefficient vanishes exactly.

For any fixed integer $J\ge1$ there are $b\ge1$ and constants $C_{D,j}$ such that
\[
                  |B_{e,j}|\le C_{D,j}(k/K)^j(b+e)^j,\qquad 0\le j\le J.          \tag{4}
\]
To prove this, first note that for $1\le j\le J$,
\[
                     |\lambda_e+j(1+\kappa e)|\ge |\lambda_e|+c_D .                \tag{5}
\]
For $x\ge\min(0,\inf_D\Re a)>-1/2$, $|y|\le\sup_D |a|$, the function $|x+j+iy|-|x+iy|$ has strictly positive infimum: its squared-modulus difference is $j(2x+j)>0$ and the modulus difference tends to $j$ as $x\to\infty$, uniformly in $y$. Adding $j e\Re\kappa\ge0$ can only increase the first modulus, while $j e|\Im\kappa|=o(1)$. This proves (5).

Assume (4) at $j-1$. The bracketed source in (3), including its factor $j$, is bounded by $C(k/K)^j(b+e)^j$, since $|\lambda_e|\le\beta_k e+C_D$, $|1-p|\le2$, and $|\kappa|e(s-j+1)\le C e k/K$. For the comparison sequence $(b+e)^j$,
\[
 |\lambda_e|[(b+e+1)^j-(b+e)^j]\le C_J(\beta_k+C_D/b)(b+e)^j.
\]
Choose $b$ large, then $k$ large, so this cost is at most $c_D(b+e)^j/2$ simultaneously for $1\le j\le J$. By (5), a large fixed multiple of $(k/K)^j(b+e)^j$ absorbs the source. Backward induction from the zero exterior value at $s<j$ establishes (4).

## Truncation and integration of the defect

Let $q_D=\sup_D(|a|-\Re a)$, choose an integer $J>q_D+2$ and put $r=J+1$. Approximate (2) by its first $J$ binomial coefficients,
\[
             P_{e,d}=\sum_{j=0}^{\min(d,J)}\binom d j B_{e,j}/(s)_j.
\]
Write $\mathcal G$ for the right side of (2) minus its left side as an operator on functions. The full stencil has binomial degree at most one greater than its input. Equation (3) cancels every degree through $J$. Thus $(\mathcal GP)_{e,d}=0$ for $s<r$, and, for $s\ge r$, its only term is
\[
 \frac{\binom d r}{(s)_r}\,r\,[\lambda_e(p-1)B_{e+1,r-1}-\kappa e(s-r+1) B_{e,r-1}].
\]
Using (4) exactly as in its source estimate gives
\[
             |(\mathcal G P)_{e,d}|\le C_D\frac{(d)_r}{(s)_r}
                                      (k/K)^r(b+e)^r ,\qquad s\ge r.        \tag{6}
\]

To integrate (6), use the finite-time complex marked transition operator $\mathcal T_t$. U removal chooses one of the $s$ remaining labels uniformly; a double hit pays $p$; the continuous penalty is $\exp[-\kappa\int e(t)d(t)dt]$. These finite-time operators represent (2) by the matrix exponential (or its holding-time expansion). Counts may continue after $d=0$ with terminal value one and no penalty. At $e=k$ the U clock stops. Up to time $t$ use a real comparison U chain with rates $\widetilde\lambda_e=\beta_k e+|a| f_e$, also stopped at $k$. Each jump contributes a ratio of modulus at most one because $|\lambda_e|\le\widetilde\lambda_e$. The modulus of the survival-density ratio, including the last unfinished interval, is at most $e^{q_Dt}$ because $0\le f_e\le1$. At simultaneous zero comparison and physical rates, no jump occurs. V expiries retain their original real distribution. The mark and killing have modulus at most one.

Conditionally on the real U count history, its removal order is a uniform permutation independent of the initial V clocks. From $s_i=k-e_i\ge r$ remaining labels and $d_i$ double-live ones, the conditional expectation of $(d(t))_r/(s(t))_r$ on $s(t)\ge r$ equals $(d_i)_r e^{-rt}/(s_i)_r$ there, by sampling $r$ distinct remaining labels. When $s(t)<r$ the defect is zero. Also, enlarging $b$ if needed, the real count chain satisfies
\[
 \widetilde\lambda_e[(b+e+1)^r-(b+e)^r]\le(b+e)^r
 \quad\Longrightarrow\quad
 \mathbb E (b+e(t))^r\le (b+e_i)^r e^{t}. 
\]
This follows by the same drift bound as in (4) and Gronwall's inequality. Combine these estimates in (6) and integrate over $t\ge0$. The integral of $e^{(q_D+1-r)t}$ is finite. Duhamel's identity gives
\[
 |R_{e_i,d_i}-P_{e_i,d_i}|\le C_D (k/K)^r (b+e_i)^r
                                     \frac{(d_i)_r}{(s_i)_r}                 \tag{7}
\]
when $s_i\ge r$; the difference is zero for $s_i<r$. For the identity, $\mathcal T_TP-P=\int_0^T\mathcal T_t\mathcal G P\,dt$ and $\mathcal T_TP\to R$ for each rank. In fact $P-R=0$ at $d=0$, and on the finite space with that zero boundary the generator is triangular with strictly negative-real-part diagonal entries by (2).

Since $(d)_j/(s)_j\le(d/s)^j$ and $k/s_i\le 1+e_i$ for $s_i\ge1$, equations (4), (7) yield the continuation bound
\[
 |R_{e_i,d_i}|\le C_D(1+e_i)^{2r}(1+d_i/K)^r .                            \tag{8}
\]
It also holds for $e_i=k$, when $d_i=0$. From $e_i=1$ and $d_i\le K$ the nonconstant terms give $|R_{1,d_i}-1|\le C_D d_i/K$.

## The one-unit damping and the threshold

For $e_i=1$ use the exact identity $R=\mathcal T_1 R$. Under the real U comparison, the modulus of each path's marked and killed weight on that unit interval is at most
\[
                     \prod_{i=1}^d e^{-c\min(1,V_i)/K},
\]
where $V_i$ are independent unit exponentials for the initially double-live labels. Indeed $e(t)\ge1$ and $\Re\kappa\ge1/(2K)$ while a label remains double-live. If a U removal ends its contribution early, the factor $|p|\le1/2$ pays for the missing duration, which is at most one. Averaging this product gives $e^{-c' d/K}$ as an upper bound since $\mathbb E\min(1,V_i)>0$ and $K\to\infty$. It is independent of the real U count path; the continuation (8) is bounded there by $C_D(1+e(1))^{2r}(1+d/K)^r$. At time one the $2r$-th moment of the real count starting at one is bounded uniformly by the same drift calculation. Including the finite density factor $e^{q_D}$ gives
\[
 |R_{1,d}|\le C_D(1+d/K)^r e^{-c'd/K},\qquad |R_{1,d}-1|\le C_D d/K.        \tag{9}
\]
The second bound at $d>K$ follows from the first. Both bounds hold with enlarged constants for $C_d=(1-d/k)R_{1,d}+(d/k)pR_{1,d-1}$, $C_0=1$, by $d/k\le d/K$ for large $k$ and omission of the exterior term at $d=k$.

Take $j=\lfloor K\rfloor$. At the initial U count $e=0$ the exact first-U threshold identity is
\[
 R_k=P_j R_{0,j}+\sum_{d=j+1}^k \pi_d C_d,\qquad
 P_j=\prod_{\ell=j+1}^k\frac{\ell}{\ell+a},\quad
 \pi_d=\frac{a\,\Gamma(k+1)\Gamma(d+a)}{\Gamma(k+1+a)\Gamma(d+1)} .
\]
Here $R_{0,j}-1$ equals the integral against $a e^{-at}dt$ of $\mathbb E(C_{D_j(t)}-1)$, where $D_j(t)$ is binomial with mean $j e^{-t}$. This identity follows on the positive axis from the first-U time and extends by absolute convergence using (9) for $\Re a>-1/2$. Hence $|R_{0,j}-1|\le C_D j/K$. The gamma-ratio bounds $|(k/K)^aP_j|\le C_D$ and $|\pi_d|\le C_D k^{-\Re a}d^{\Re a-1}$ together with the exponential tail in (9) give local boundedness of $(k/K)^a R_k$ throughout the half-plane. Its positive-axis limit at $\beta_k\to0$ is $e^{-\gamma_E a}$ by the real immigrant-clan calculation in the asymmetric theorem. Local holomorphy at sufficiently large rank on every compact follows from the pivot bound after (2). The normal-family and identity theorems give (1) and convergence of all fixed derivatives.
