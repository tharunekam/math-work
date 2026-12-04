# Root and independent review: finite conditional dense saddle

2026-12-04. Final proof DENSE_FINITE_CONDITIONAL_LEFT_DISK.md, blob 90a31c368ae466b023e6a49a41cec8e8c1f5a563. Certificate dense_left_certificate.py, blob 0d470434976e9d0023d2589cb5cea7fe450238d1.

Root and the independent saturated-negative proof agent read the proof and interval certificate. Root independently reran the complete 64-column computation on the immutable script, obtaining exit zero, path-length upper bound 1.0368741978279077 and Gaussian exponent upper bound 1.4679251432391558. Verdict: PASS for the stated conditional theorem.

The theorem concerns the finite cube partition at the analytic complex pressure cutoff, uniformly on Re v<=0, |v|<=2, for all sufficiently large k. It proves a nonzero Gaussian prefactor there. The physical transform still integrates over the cutoff; this proof supplies no nonvanishing claim for that outer integral.

## Exact conditional identity and empirical bound

The one-site normalization, including its v factor, is 1/E(0). The conditional measure K_x has total mass one because its atom and integrated density add to (D+vg)/Y. Its tail and averaged tail are the stated functions. The positive uniform U-quantile law follows from the actual pressure equations. Expanding the finite mean-field interaction includes the diagonal terms; the centering identity leaves the precise negative linear field in equation (2).

Analytic continuation starts from the genuine positive-real one-site law and the entire normalized finite cube integral. At a fixed rank all resulting integrands are uniformly bounded on compact parameter neighborhoods, so the identity theorem is applicable. It does not assume an order on a complex path.

Root checked the integration-by-parts sign in the empirical tail integral. Factoring the one-site endpoint exponential removes the atom from the exponential remainder. The global elementary inequality |1+z|<=exp(Re z+|z|^2/2) requires no small-z assumption. Its remainder bounds give exactly C_0 k||e||_infinity^2. The certified C_0<2 leaves a strict moment margin under the sharp empirical-process tail inequality.

## Gaussian nonvanishing

On bounded empirical-bridge events the second-order expansion has a uniform vanishing remainder. The quadratic kernel is continuous in the path and parameter, and the empirical measures converge against its continuous functions. The moment margin supplies uniform integrability, including along every convergent parameter sequence.

The limiting quadratic form is represented by a complex measure of uniformly bounded total variation on the square, including its diagonal measure. Piecewise-linear Brownian-bridge interpolation has evaluation vectors of Euclidean norm at most 1/2. Integrating their rank-one matrices therefore bounds the matrix trace norm by one quarter of the measure's total variation, independently of interpolation rank.

Gaussian integrability makes I-2 Re B positive definite. The finite complex Gaussian integral equals the inverse square root of its nonzero determinant. The trace-norm upper bound on that determinant gives a uniform positive lower bound on the expectation's modulus. Dominated convergence preserves this bound. This step proves actual nonvanishing of the limiting prefactor; analyticity of a limiting pressure alone would not suffice.

## Continuous interval certificate

The parameter squares cover every point of the half disk; only squares whose nearest corner lies outside it are excluded. Reflection supplies the lower half. Midpoint floating-point iterates choose trial centers only. Invariance and the Lipschitz bounds are independently enclosed on each complete parameter and spatial cell. The rectangular interval for the local ball safely contains the complex norm ball; the latter is contained in the previously proved radius-four domain.

Prefix and suffix averages enclose partial edge cells by the extrema of the neighboring full-average endpoints. The signed cumulative-sum allowance 2^(-43) exceeds the 128-step roundoff bound. All endpoints are dyadic, elementary operations are directed outwards with nextafter, and the positive exponential is replaced by the proved rational upper bound. Root checked the derivative inclusions and the formulas for |t'|, |g'| and |y'/Y^2|, as well as the directly accumulated reverse suffix spans. No subtraction of upper integral bounds is used.

The receipt records exact script hashes, Python and NumPy versions, full stdout and exit status. This is a rigorous outward-rounded ordinary-mathematics certificate under the stated IEEE binary64 assumptions; it is not a Lean or official checker receipt.
