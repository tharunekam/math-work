# Paired polynomial norms in the bivariate Taylor estimate

In the notation of bivariate-wick-bounds.md let X=B₀ and Y=CΔ be positive semidefinite. Write λ_X,λ_Y for operator bounds, F_X,F_Y for Frobenius bounds and M≥tr(XY). The degree-2h paired polynomial has bidegree components P_{2h,j} with Hilbert tensor normalization as in that paper. Its mixed squared norms have an exact generating identity,

    Σ_j (2h−j)! j! ‖P_{2h,j}‖² zʲ = [tʰ] det(I−t(X+zY)²)^(−1/2).

To verify it for z≥0, take independent circular complex Gaussian fields of covariance X and Y. Sum their quadratic power and take its hth power divided by 2ʰ h!. The distinct bidegrees are orthogonal. The Gaussian quadratic-moment generating identity gives the right side. Polynomial continuation identifies the coefficients.

An absolute upper for the jth coefficient of tr(X+zY)^m, for 0<j<m, is binom(m,j) M λ_X^{m−j−1} λ_Y^{j−1}. Each mixed cyclic word contains boundaries X|Y and Y|X. Split the two boundary factors into matrix square roots. Twice applying the Hilbert–Schmidt product bound uses ‖X^{1/2}Y^{1/2}‖_F²=tr(XY), and the other factors cost their operator norms. For j=0 and even m≥4 use tr(X⁴)λ_X^{m−4}; at m=2 use F_X², and at j=m use F_Y² λ_Y^{m−2}. The determinant log-derivative recurrence now majorizes every squared norm by fixed-point integer arithmetic. Take the lesser of its square-root bound and the previous Newton bound for P.

All pure quadratic factors can also be grouped before multiplying the nonquadratic clusters. Form the formal series R as the exponential of the signed power sums with lengths at least three. Its constant coefficient is one. The absolute norms of its bidegrees obey the preceding Newton recurrence with only lengths at least three. For D, the part of e_k containing at least one such power sum, use D=P(R−1). Multiplication in the normalized holomorphic tensor Hilbert spaces is contractive, so the convolution of the grouped upper norms gives a second bound on D. The implementation compares it with the ungrouped recurrence. This improvement affects the original nonlinear remainder and has no periodicity, sparsity or band-order premise.
