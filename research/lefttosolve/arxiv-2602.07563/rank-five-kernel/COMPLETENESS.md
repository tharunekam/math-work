# Completeness of the local multiplier certificate on a compact parameter box

Let F(t,w) be a real polynomial (or a polynomial in w with polynomial parameter coefficients) for t∈[0,1]^s. Write d_j for an upper bound on its degree in the jth parameter. Suppose F(t,w)≠0 whenever t is in the box and |w|≤1. Then some finite rational rectangular subdivision admits this certificate: on each small box, multiply F by a single rational polynomial Q(w). Every tensor Bernstein coefficient of QF on that box has constant term strictly larger than the sum of the absolute values of its other w-coefficients. The converse follows by positive Bernstein averaging.

Here “Bernstein coefficient” denotes the usual normalized control coefficients of degree (d₁,…,dₛ). The unnormalized homogeneous rows used in the rank-five case differ by positive products of binomial coefficients. The theorem holds at the closed parameter and spectral boundaries.

**Proof.** Fix t₀ and set p(w)=F(t₀,w). The finite zero set of p is disjoint from the closed unit disk. Consequently 1/p is analytic on some disk of radius strictly larger than one; the nonzero constant case is immediate. Its Taylor coefficients are real and absolutely summable. In the coefficient ℓ¹ norm, a submultiplicative norm by convolution, its partial sums q satisfy ‖qp−1‖₁→0. Approximating the finitely many coefficients of one such q by rationals gives a rational Q such that ‖Qp−1‖₁<1/3.

The normalized Bernstein control coefficients are continuous in the lower and upper endpoints of a parameter box, even at a collapsed box. In one variable this follows directly from the polynomial formula

C_j(a,b) = [X^j] ((1+X)^d F((a+bX)/(1+X),w)) / binom(d,j).

At a=b=t₀, every C_j equals p. Applying the same formula in each parameter gives the tensor statement, since the normalizing factors factor by axis. There are finitely many coefficient rows. Thus there is a neighborhood U of t₀ such that, whenever both endpoints of each coordinate interval lie sufficiently near the corresponding coordinate of t₀, every row C satisfies ‖QC−1‖₁<2/3. Take a finite cover of the parameter cube by such open boxes and a rational grid fine enough that each closed grid cell lies in one box of this cover. Each row from the cell then obeys ‖QC−1‖₁<1, which implies (QC)₀>Σ_{r≥1}|(QC)ᵣ|. This argument includes collapsed coefficient degrees d_j=0.

If F has rational coefficients, grid endpoints and Q are rational. Each exhibited inequality is therefore decidable by integer arithmetic. Enumerating grid sizes and finite lists of rational multipliers fairly eventually finds a certificate whenever F is zero-free on the entire compact product. Conversely, any successful search is a proof, because the positive Bernstein weights sum to one. A real rational disk radius is absorbed into w by a positive linear change of variable. Disk automorphisms can reduce the required degrees but are unnecessary for completeness.

For an unbounded quadrant, the same conclusion applies whenever the appropriately homogenized polynomial is zero-free on a compactification that includes the infinite faces. A nonzero polynomial at every finite board alone does not imply that extra boundary hypothesis. Completeness at each fixed degree and parameter dimension supplies no uniform bound on the required subdivisions or multiplier degrees across problem ranks.
