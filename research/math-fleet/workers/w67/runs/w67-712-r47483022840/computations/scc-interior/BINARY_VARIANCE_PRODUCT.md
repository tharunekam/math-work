# A product bound on row and column degree variances

Sample each part independently according to its normalized weights. Let X∈{0,1} indicate the arc from the sampled row to the sampled column. Put d=E X, u=E[X|row], c=E[X|column], F=u−d, G=c−d and h=X−u−c+d. Denote α=E F², β=E G² and γ=E h². For every finite bipartite tournament with positive weights,

    d(1−d) = α+β+γ,       γ ≥ 4αβ / max(1+d,2−d)².

The first identity is the orthogonal variance decomposition. To prove the second, let Π be double centering in the product probability space: subtract both conditional means and add the global mean. This is an orthogonal projection. Put m=d+F+G=u+c−d. Since F and G are independent and centered, Π(m²−m)=2FG. Binary idempotence gives 0=X²−X=m²−m+(X+m−1)h. Consequently 2FG=−Π[(X+m−1)h]. The coefficient X+u+c−d−1 belongs to [−1−d,2−d] pointwise. Taking squared norms, using orthogonal contraction and E[F²G²]=αβ proves the assertion. The actual supremum of the coefficient on occupied cells may replace its stated uniform bound.

In the raw mass notation of DISTANCE_INTERACTION.md, P=AB, α=V_A/P², β=V_B/P² and γ=τ/P. Equivalently,

    V_A+V_B + 4V_A V_B/[P² max(1+d,2−d)²] ≤ P² d(1−d).

This imposes a dimension-independent nonlinear relation on the two variances and the total weighted arc fraction. It does not assume stationarity or a support rank bound.

Run `node verify_binary_variance_product.mjs`. It checks the exact signed interaction product on every cell, the projection contraction, coefficient bound and final inequality on 23,760 weighted orientations through all 3×4 matrices. Both first-order degree variances are positive in 22,648 of the tests.
