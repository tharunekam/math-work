# Residual edge flow and a limit of square estimates

The all-graphs high-minimum-degree ratio has a published counterexample. The [minimum-degree transfer](HubTransfer.md) records references and a separate irregular construction. These covariance identities can still test restricted graph families.

This extends the finite-graph analysis in [HardCoreVariance.md](HardCoreVariance.md). Use its notation for the hard-core measure at activity $x$, the size $K$, the available set $R$, mean $m$, size variance $v$, residual-edge count $e$, and regression error $H$. Throughout $p=x/(1+x)$. Write $c$ for the maximum common-neighbor count of a nonedge, with $c=0$ when there are no nonedges.

## Localizing the four-corner estimate

For a configuration $I$, write $B(I)$ for the sum of squared residual codegrees over its addable nonedges and $U(I)$ for the number of nonedges in $I\cup R(I)$. Set $B/U=0$ if $U=0$. Then
$$ H\ \ge\ p^2\mathbb E[B/U]. \tag{4} $$
Indeed, the base of any square has at least one admissible pair. Divide the four-corner bound by $U$ at its base before summing. Adding a vertex can only shrink $I\cup R(I)$, so $U$ at every base contributing to a fixed corner $J$ is at least $U(J)$. Exactly $U(J)$ terms can charge that corner. Each squared value has total coefficient at most one after rerooting.

There is a ceiling on the resulting lower estimate. For a triangle-free graph on $n$ vertices of maximum degree $\Delta$, put $s=K+r$. A wedge count gives
$$
 B \le c\sum_{u\in R}\binom{d_R(u)}2\le c(\Delta-1)e,
 \qquad B\le c(s-1)e .
$$
The edgeless case is immediate. Since $s$ vertices induce a triangle-free graph, Mantel's bound gives $U\ge s(s-2)/4$. For completeness, along each edge the endpoint degrees sum to at most $s$; summing over edges and applying Cauchy–Schwarz yields $4e^2/s\le\sum d^2\le se$. Also $n\le(\Delta+1)K+r\le(\Delta+1)s$ since every vertex outside $I\cup R$ has an occupied neighbor. For $n/(\Delta+1)>2$, these inequalities give
$$
 p^2\mathbb E[B/U]\le \frac{4p^2 c}{n/(\Delta+1)-2}\mathbb E e. \tag{5}
$$
Consequently the right side of (4) is $o(\mathbb E e)$ along graphs with $n/(\Delta+1)\to\infty$ and $c(\Delta+1)=o(n)$, uniformly in activity. The original global estimate is bounded by $p^2 c(\Delta-1)\mathbb E e/i_2$, where $i_2$ is the original number of nonedges. With $\Delta=o(n)$ this too is $o(\mathbb E e)$. Formula (1) in the companion note compares $H$ to $2\mathbb E e$. These specific lower bounds on $H$ therefore cannot supply pointwise cancellation in the indicated regimes. Their ceiling is a statement about the estimates, and gives no upper bound on $H$ itself.

## An exact statistic with a different normalization

For any real statistic $f$ on configurations,
$$
 \operatorname{Cov}(K-xr,f)=x\mathbb E\sum_{u\in R} [f(I+u)-f(I)].
$$
This follows by summing over a set with a marked occupied vertex and deleting the mark. Apply it to $f=e$. For $u\in R$, adding $u$ removes the closed neighborhood of $u$ in $G[R]$ from $R$. The edges lost are counted by summing the degrees of the neighbors of $u$ and subtracting once the edges internal to those neighbors. Summing over $u$ gives
$$
 F=\mathbb E\left[\sum_{u\in R} d_R(u)^2-3\,t(G[R])\right],\qquad
 \operatorname{Cov}(K-xr,e)=-x F, \tag{6}
$$
where $t$ counts unordered triangles. In the triangle-free setting $F$ is just the expected sum of squared residual degrees.

Let $q=\operatorname{Cov}(K,e)=d\mathbb E e/d\log x$ and $s_e=\operatorname{Var}(e)-q^2/v$. Project $e$ off the constants and $K$, and do the same for $r$. The residual covariance equals
$$
 \operatorname{Cov}(r,e)-\frac{\operatorname{Cov}(r,K)q}{v}
 = F+\frac{mq}{xv}
$$
by (6) and $x\operatorname{Cov}(K,r)=v-m$. Cauchy–Schwarz yields
$$
 Hs_e\ \ge\ \left(F+\frac{mq}{xv}\right)^2. \tag{7}
$$
If $s_e=0$, the numerator vanishes. In particular, (7) offers a candidate lower estimate on the actual stability term using a residual-graph statistic weighted over the full population of sets. The numerator can exhibit cancellation. Neither its magnitude nor the variance denominator is controlled here at the Ramsey scale.

## Exact enumeration on four triangle-free graphs

At $x=1$, the table gives the maximum size, number of independent sets, maximum-to-mean ratio, susceptibility divided by the mean, fraction of $2\mathbb E e$ supplied by the exact $H$, and fraction of that $H$ detected by (7). Values shown to six decimals come from exact rational arithmetic. The graph descriptions specify all edges in the accompanying script.

| Graph | $\alpha$ | $Z(1)$ | $\alpha/m$ | $v/m$ | $H/(2\mathbb E e)$ | Fraction of $H$ from (7) |
|---|---:|---:|---:|---:|---:|---:|
| Five-cycle | 2 | 11 | 1.466667 | 0.303030 | 0.025000 | 1.000000 |
| Petersen graph | 4 | 76 | 1.688889 | 0.298246 | 0.098039 | 0.640290 |
| Circulant on 13 vertices, differences $\pm1,\pm5$ | 4 | 183 | 1.443787 | 0.280790 | 0.048536 | 0.960697 |
| Folded five-cube | 5 | 393 | 1.615954 | 0.274273 | 0.073365 | 0.683003 |

The exact stability correction is a small fraction of the pointwise Bernoulli threshold in these examples, even where (7) sees all of it. The integral in the companion note permits activity-dependent errors and cancellation. Small graphs by themselves do not decide its high-minimum-degree behavior.

The script [verify_hard_core.py](verify_hard_core.py) checks (4), (6), (7) on all 1,099 labeled graphs on one through five vertices at three rational activities. It checks (5) in denominator-free form on every triangle-free graph in that set. The script [hard_core_examples.py](hard_core_examples.py) reproduces the table. Equations (4)–(7) have paper proofs here. No new formalization of the weighted measure or asymptotic Ramsey theorem accompanies these additional calculations.
