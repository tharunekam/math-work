# Both directional nonaxis distances are on the full original-input scale

For a sufficiently large eligible original offset u, let D₋(u) and D₊(u) be the distances to the closest smaller and larger eligible shifts v of the same parity whose |u−v| is nonaxis. Uniformly in u,

    u/C < D₋(u) < u,       u/(C−1) < D₊(u) ≤ 4097u,

where C=(25+11√5)/2 is the optimal constant proved in 56abcec092717d38e318fb0821ad5e8100b257db. Thus the logarithm of either distance is log u+O(1) on every sufficiently large original input, even those with repeated original labels. These are geometric candidate distances; genuine prime witnesses must satisfy the corresponding lower bound.

For the smaller direction there are Θ((log u)²) distinct eligible same-parity v≤u/2 from the earlier uniform count. At most O(log u) of them can give an axis difference. Indeed u−v lies in [u/2,u], allowing O(1) leading ordinary indices in F_i−F_j (use F_(i−2)≤d<F_i), and O(1) leading squared indices (use F_(i−1)²<d<F_i²). Each leading index has O(log u) choices of the smaller term. In particular a proportion 1−O(1/log u) of those shifts have nonaxis differences.

For the larger direction take the first k with F_k²>u; then F_k²≤4u. Pick t in [k+3,k+5] so F_t has parity opposite to u. For every odd Fibonacci c≤u/4, put v=F_t²+c. Its parity matches u, and v is eligible. We have F_(t−3)²≥F_k²>u, so F_t²−(u−c) lies strictly in the gap (F_(2t−2),2F_(2t−3)) in the ordinary-difference dictionary. For sufficiently large u the only possible squared-difference leading index is t, because the adjacent squared-leading ranges are separated from F_t² by more than u: use F_(t−3)²>u, F_(t−1)≥2F_(t−3), and F_(t+1)≥1.5F_t. Thus the distance is an axis only when u−c is a Fibonacci square. The interval [3u/4,u] contains at most one such square for large u, by geometric growth. There are ≫log u remaining admissible choices of c, all giving positive nonaxis differences. Since F_t≤32F_k, v≤4097u. This proves the upper bound. For u≤2m and sufficiently large m these alternatives yield positive odd residuals; primality is a separate predicate.

Write H=log_φ m and count distinct original shifts u≤2m. For D equal to either directional distance, their minimum or their maximum, uniformly for 0≤θ≤1,

    #{u : D(u)>m^θ} = (4/9)(1−θ²)H² + O(H).

On each parity replace 4/9 by 2/9. Indeed D is between absolute positive multiples of u, so only O(H) inputs lie within the constant-width logarithmic boundary strips, using the original uniform square-shift count. The earlier all-displacement law e5b5d4860ec874e984e611ac9d2822796950240d gave (4/9)(1−θ)²H²+O(H) for the ordinary nearest neighbor. The two laws concern explicitly different allowable residuals. The small finite set without a smaller nonaxis neighbor has no effect on the error bound.

The two logarithmic quantities log D_nonaxis/log m and log D_any/log m now have the limiting order-statistic law of the maximum and minimum of two independent uniform [0,1] coordinates, respectively, by 480383541a5541b0928e6458fbb7d9dab6b07ab2. More precisely the two quantities are jointly distributed as these order statistics; the two order statistics themselves are dependent. The ratio log D_any/log D_nonaxis converges in distribution to Uniform[0,1] independently of log D_nonaxis/log m in the limit. This holds on every sequence of increasing original prime roots.
