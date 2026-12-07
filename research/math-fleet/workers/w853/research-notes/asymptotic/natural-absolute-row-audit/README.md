# The natural row distance from uniform is below 0.588

Let \(S=\operatorname{diag}(a/n) D\operatorname{diag}(a/n)\) be the symmetric stochastic scaling of \(D_{ij}=|i-j|\), and let \(J_{ij}=1/n\). For every \(n\ge21\),
\[
 \max_i\sum_j|S_{ij}-J_{ij}|<0.588 .
\]
This is an a priori input in the medium-displacement norm comparisons. Some older ledgers calculate a looser profile quantity while mentioning \(0.605\) in a row bound. The five programs for orders 400–999 construct that row variable without using it in their final inequalities. The original 1500-order cycle comparison does use it. The bound here holds throughout their domains.

Let \(x_i=(i+1/2)/n\), let \(g\) be the published extrapolated linear natural profile with 4096 knots, and \(f_x(y)=1-g(x)g(y)|x-y|\). The prerequisite natural-scale certificate is tree 2a6799553e437852fee263a9910e09a53abb61ab, README 742d56fb5bcc0d091052111a162280ef3e1f78ea. It proves \(a_i/g(x_i)\in[1/E,E]\) with \(E=1.000040\) for every \(n\ge1000\), together with \(g\le2.55,\ |g'|\le4\), and derivative variation of \(|x-y|g(y)\) at most 29. Thus \(f\) is separately Lipschitz with constant 16.71 and \(\operatorname{TV}(\partial_y f_x)\le74\).

For a continuous piecewise polynomial \(f\) with derivative \(v\), passage to \(|f|\) gives
\[
 \operatorname{TV}((|f|)')\le 2\operatorname{TV}(v)+2\|v\|_\infty .
\]
To see this, a zero at which the sign does not change adds no variation. At a crossing let the two one-sided derivative limits be \(A_j,B_j\), of the same weak sign, and choose \(c_j\) to be the one of smaller magnitude. The change in the jump magnitude is \(2|c_j|\). Crossing orientations alternate. Total variation of the ordered derivative values therefore bounds \(\sum_j(|c_j|+|c_{j+1}|)\) over adjacent pairs, at least \(2\sum |c_j|-2\|v\|_\infty\). A zero interval permits the artificial sign switch at an interior point where both derivatives vanish. The finitely piecewise-quadratic functions here meet these hypotheses. In particular the derivative variation of \(|f_x|\) is below 182.

Write \(K=4096\). The checker computes all \(K\) row means of \(|f|\) on the \(K\)-site midpoint grid, with the knots rounded to the nearest \(10^{-4}\). The sign of every tabulated summand is taken from exact integers. The rounding changes a two-coordinate product by at most \(0.000255015\). For an arbitrary row site \(x\), use the nearest coarse knot at cost at most \(16.71/(2K)\). For the two midpoint quadratures in \(y\), from the \(K\)-grid to Lebesgue measure and then to the \(n\)-grid, the costs are at most \(182/(8K^2)\) and \(182/(8n^2)\). The composite midpoint error of a function with derivative variation \(V\) is bounded by \(V/(8n^2)\), by linearity from a unit derivative jump. Replacing \(g(x_i)g(x_j)\) by \(a_i a_j\) costs at most \(E^2-1\) after summing a row, since \(g(x_i)g(x_j)/(a_i a_j)\in[E^{-2},E^2]\) and the true row sums to one.

At \(21\le n<1000\) the symmetric trial scales have their row residual and \(1.000001\) multiplicative enclosure proved again from integer tests. The program evaluates every actual site and includes the direct quantization error. Partial row sums use exact binary64 integer chunks of size at most 256 and accumulate into BigInt. The finite and unbounded upper values are given in the attached receipt. Run `node natural-row-absolute.cjs /path/to/asymptotic/natural-profile/profile.json`.
