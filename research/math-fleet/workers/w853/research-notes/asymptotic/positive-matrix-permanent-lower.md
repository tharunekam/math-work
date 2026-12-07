# The stochastic permanent lower bound using one complex variable at a time

For a nonnegative n-by-n matrix A, let p(x)=∏ᵢ∑ⱼAᵢⱼxⱼ. Suppose p(x)≥c∏ⱼxⱼ for all positive x, with c≥0. Then
\[
 \operatorname{per}(A)\ \ge\ \frac{n!}{n^n}c.
\]
In particular a doubly stochastic S has c=1, by applying weighted arithmetic–geometric mean in each stochastic row and then using the unit column sums. Taking c equal to the infimum of p(x)/∏x also gives the usual capacity statement.

The following specializes Gurvits's real-stable polynomial induction to a positive matrix. It uses only univariate factorization, arithmetic–geometric mean, and a polynomial limit in the original entries. The n=0 convention is unnecessary here; n=1 is immediate.

**Coefficient extraction.** First suppose every Aᵢⱼ is strictly positive. The real homogeneous polynomial pₙ=p has all its degree-n monomial coefficients strictly positive. Every nonempty sum of the arguments' imaginary parts, weighted by one strictly positive row, is positive when all arguments have nonnegative imaginary parts and at least one has positive imaginary part. Thus pₙ has no zero on that domain.

For m≥2 and the current polynomial pₘ in m arguments, define pₘ₋₁(y)=[t¹]pₘ(y,t). It is homogeneous of degree m−1 with every monomial coefficient of that degree strictly positive. To propagate the nonvanishing property, fix y with all imaginary parts nonnegative and one strictly positive. The univariate polynomial h(t)=pₘ(y,t) has degree exactly m since its leading tᵐ coefficient is a positive real constant. Every complex root ρ of h has strictly negative imaginary part, as (y,t) belongs to the same domain whenever Im(t)≥0. In particular h(0)≠0 and
\[
 \frac{h'(0)}{h(0)}=\sum_{\rho}\frac1{-\rho},
\]
counting roots with multiplicity. Each summand has strictly negative imaginary part. Hence h′(0)=pₘ₋₁(y)≠0. This proves the property by induction without a specialization limit in several variables.

**Loss of the scalar lower bound.** Fix strictly positive *real* y and m≥2. The same h is a real polynomial of degree m, without upper-half-plane roots by the propagated property. Conjugation forces every root to be real. Positivity of the coefficients and h(0)>0 force every root to be negative. Write h(t)=h(0)∏_{i=1}^m(1+t/rᵢ), rᵢ>0, and set q=h′(0)=h(0)∑ᵢ1/rᵢ. Arithmetic–geometric mean and t₀=mh(0)/[(m−1)q] give
\[
 \frac{h(t_0)}{t_0}\le \frac{h(0)}{t_0}\left(1+\frac{t_0q}{m h(0)}\right)^m
 =\left(\frac{m}{m-1}\right)^{m-1}q .
\]
If pₘ(y,t)≥cₘt∏y for all positive real inputs, it follows that pₘ₋₁(y)≥cₘ((m−1)/m)^(m−1)∏y. After the last extraction the coefficient is ≥c∏_{m=2}^n((m−1)/m)^(m−1)=c n!/nⁿ. The coefficient is exactly that of x₁⋯xₙ in the row product. Choosing one summand from each row identifies it with the permanent.

For an original matrix with zero entries set A(ε)ᵢⱼ=Aᵢⱼ+ε. The same starting lower bound c holds at every ε>0 because the original inputs are positive. The permanent of A(ε) is a finite polynomial in ε, so the lower bound persists at ε=0. There is no need for continuity of capacity or identification of minimizing scales in this last step.

Leonid Gurvits, *Van der Waerden/Schrijver–Valiant like Conjectures and Stable (aka Hyperbolic) Homogeneous Polynomials: One Theorem for all*, Electronic Journal of Combinatorics **15** (2008), R66. https://doi.org/10.37236/790
