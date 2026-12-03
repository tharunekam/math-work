# What positivity of the queue prefixes would give

Let $Z_i=\sum_{p=1}^i X_{p,i}$, where $X_{p,i}=\min(E_p,\sum_{r=p}^i T_r)$ as in the variance paper. Since $\delta_i>0$, nonnegativity of all joint cumulants of $(Z_1,\ldots,Z_k)$ implies nonnegativity of the scalar cumulants of the matching cost. Wästlund's Proposition 13 then gives the full zero-free disk. The same implication follows from Pringsheim's theorem applied to $\log F$: its positive-real singularities below its first positive pole are excluded by positivity and analyticity of $F$ on that interval. A grouped counterexample below now rules out this sufficient condition.

## Proven families

1. Each marginal $Z_i$ has positive cumulants of all orders from its product MGF. The cumulant of order $r$ equals $(r-1)!\sum_{j=1}^i(j/(m-i+j))^r$.
2. Every covariance $\operatorname{Cov}(Z_i,Z_j)$ is nonnegative. Each prefix is coordinatewise increasing in the independent inputs $(E_p,T_r)$, so product-measure association applies.
3. In the full length-$m$ queue one has $Z_m=\sum_{p=1}^m E_p$. For each $i\le m$ and every $r\ge1$, $\kappa(Z_i,Z_m,\ldots,Z_m)>0$ with exactly $r$ copies of $Z_m$. Exponentially tilting by $zZ_m$ makes all $E_p$ independent $\operatorname{Exp}(1-z)$ and preserves the independent horizons. Thus the one-parameter function whose $r$th derivative gives this cumulant is
$$
 \frac{E[Z_i e^{zZ_m}]}{E[e^{zZ_m}]}
 =\sum_{p\le i}E\int_0^{T_p+\cdots+T_i}e^{-x}e^{zx}\,dx.
$$
All derivatives at zero are strictly positive, by integration against $x^re^{-x}$. This argument specifies the multiplicity of the nonterminal variable.

## An exact obstruction

A stronger tempting statement applies joint positivity separately to the individual terms of the prefix sums. It fails even for a pair of components. Take $m=5$,
$$
 X=X_{2,2}=\min(E_2,T_2),\qquad
 Y=X_{1,4}=\min(E_1,T_1+T_2+T_3+T_4).
$$
Then $\kappa(X,Y,Y,Y,Y,Y,Y,Y)=-74740799/6480000000$ exactly.

The companion Python calculation treats only the two indicated labeled customers, removes each by its rate-one death jump and advances at stage rate $5-i$. For each state $(i,S)$ its MGF Taylor series satisfies
$$
 (5-i+|S|-s\,1_X-t\,1_Y)G_{i,S}
 =(5-i)G_{\mathrm{next}}+\sum_{p\in S}G_{i,S\setminus\{p\}}.
$$
The indicators record whether the corresponding observation interval is still running for a live customer. Divide the coefficient series of $s^1$ by that of $s^0$ and take $7!$ times the coefficient of $t^7$. The calculation identifies three negative cumulants among the 100 ordered pairs formed from the ten possible components through stage 4. This obstruction concerns the separate labeled components; a separate computation below treats the sums themselves.

## Prior sources

Wästlund's February paper already states scalar cumulant positivity as Conjecture 10 and its implication for Conjecture 11 as Proposition 13. Its Figure 5 documents negative-real-part zeros in a $20$ by $20$ example. https://arxiv.org/html/2602.07563v1

Gilles Mordant's August 2026 preprint establishes a Gaussian limit; the abstract states the main theorem for uniform entries. Wästlund's September 24 seminar abstract describes the exponential-entry model, an exact sampling formula, and an alternative proof of the Gaussian limit. Thus the square-case CLT and sampling strategy predate this work. https://arxiv.org/abs/2608.05123 and https://www.maths.lu.se/kalendarium/?evenemang=workshop-complexity-problems-theoretical-computer-science-neural-networks-clt

## Reproduced and historical checks

The restored program `prefix_grid.py` directly expands the queue recursion in formal variables marking the cumulative prefixes. At stage $i$, each live customer earns $\sum_{j\ge i}x_j$ per unit time. For a multivariate MGF $f$ and $L=\log f$, extraction of Taylor coefficients uses $(\sum x_i\partial_i)f=f(\sum x_i\partial_i)L$. Hence a coefficient of $L$ has the sign of the corresponding joint cumulant. The newly executed grid in `prefix-grid-results.txt` found 17,424 strictly positive exact Taylor coefficients, with its $(k,m,\text{order})$ ranges explicitly listed. A historical recovery note recorded 22,140 positive tests in an earlier run. Its exact grid was not recovered, so the counts are separate and need not represent disjoint tests. The finite evidence does not prove the mixed-cumulant conjecture.

The cubic-cutoff argument and constants were rederived and independently tested against the published ghost recurrence in `audit_reconstruction.py`. The grid recorded in `audit-results.txt` is a fresh check. These numerical checks supplement the inequalities in `rectangular-disk.md`. The sharp conjectured disk in the balanced, general-size regime remains open.

## Counterexample for the sums themselves

For $m=7$, mark $Z_3$ by $x$ and $Z_6$ by $y$. The exact derivative $D(y)=\partial_x\log E e^{xZ_3+y Z_6}|_{x=0}$ is
$$
 \frac{3}{32(3y-7)}+\frac{6}{5(2y-7)}-\frac{11}{8(y-3)}
 -\frac{437}{32(y-5)}+\frac{87}{5(y-6)}-\frac6{y-7}.
$$
Its $y^{14}$ coefficient equals $-160262761971231322912755737/68122318582951682301000000000000000$. Multiplication by $14!$ gives the negative joint cumulant. The nearest pole at $y=7/3$ implies that all sufficiently high coefficients are negative as well. The original multivariate test grid did not include this combination.

Two calculations give this exact value. The C++ GMP program `bivariate_stress.cpp` expands the physical event-path recursion, checks the independent $Z_1$ identity, divides by the explicit marginal transform of $Z_6$, and takes the multivariate logarithm. The Python program `grouped-counterexample.py` independently differentiates the binomial-observable recurrence as rational functions over $\mathbb Q(y)$, then divides numerator by denominator at the origin. Both outputs are saved beside the programs. The failure of the coefficientwise lift leaves positivity on the matching cost's specific harmonic-weight curve unresolved.
