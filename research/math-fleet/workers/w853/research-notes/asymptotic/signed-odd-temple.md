# An odd principal-mode enclosure for a permuted distance kernel

In this note J is the uniform matrix, B=J-S is the real symmetric centered stochastic matrix, and B₀ its natural analogue. Write a_i and b_i=a_i v_i for the two numerical scales, in units n times the original diagonal scale. Use a rational reflection-odd vector w of the original path. The accompanying finite calibration proposes w by power iteration on the natural odd distance matrix, rounds it to 10⁻⁸ and enforces exact antisymmetry. Every statistical claim below is recomputed by integer outward bounds on this specific rational vector and on the true natural scales.

Put x=w/a coordinatewise, mu=mean(x²), and ν=−n⁻³ sum_ij |i-j| w_i w_j. For the recorded orders, .178000≤mu≤.178300 and .088950≤ν≤.089170. The standard deviation of x² is ≤.082, max|x|≤.517, and ||B₀ x−.5x||₂/sqrt(n)≤.000030. The latter follows by computing the signed distance sum for each row and applying the true natural scale interval twice, using division for x. The squared Frobenius norm of the odd compression of B₀ is at most .257: its (i,j) entry is a_i a_j(|n-1-i-j|−|i-j|)/(2n²). These checks need no accuracy assumption about the power-method iteration.

The perturbed trial y=x/v=w/b is still odd. Its Rayleigh numerator divided by n is ν−(2/n³)sum_d delta_d c_d, c_d=sum_i w_i w_{i+d}. Exact lag differences give −2.550≤c_{d+1}−c_d≤.875. By Abel summation its numerator therefore lies in [ν−2.550q/n,ν+.875q/n]. For the denominator let D₂ bound sum_i(v_i−1)² and let q s_+ and q s_- bound the two signed total scale masses as in cutoff-260. With sd=sqrt(D₂/n), the lower bound on mean(y²) is the larger of mu/v_+² and

    mu−2(mu s_+ q/n+.082 sd).

Use (1+d)^−2≥1−2d and center x² about its mean before Cauchy–Schwarz. The upper bound is the smaller of mu/v_-² and

    mu+2(mu s_- q/n+.082 sd)+3(.517)² D₂/(n v_-⁴).

Here d=v−1, and Taylor's formula bounds the quadratic remainder by 3d²/v_-⁴. Denote the resulting Rayleigh interval by [L,H] and the positive denominator lower bound by D. The code uses outward endpoints for mu as appropriate.

For a pointwise residual at the scalar .5, on the odd subspace one has

    B y−.5 y= V(B₀ x−.5x)+.5(V−V^−1)x−diag(b) E w/n²,

where E_ij=delta_|i−j|. The second term divided by sqrt(n) is bounded by .5(1+1/v_-)(.517)sd. For the third, Abel summation uses the same two-sided smooth difference as in raw-abel-scale.md, now on w without an a_i multiplier. Its centered-row smooth coefficient satisfies sqrt(n)max_d ||Δ_d w||₂/2≤3.420. Because w is odd, the endpoint term is a difference of reversed nonnegative prefix vectors times w_0, with |w_0|≤.420. Its square-sum is at most 2 sum P_d². Thus a bound for the normalized residual is

    R = v_+ (.000030) + .5(1+1/v_-)(.517)sd
      + M[3.420q/n + .420 sqrt(.656 q (q/n)^(2/3)/n)],   M=max b_i.

The natural odd compression is positive semidefinite and its top eigenvalue is ≥ν/mu. Every other odd eigenvalue is ≤sqrt(.257−(ν/mu)²). By min-max for the congruence V B₀ V and Weyl for the signed distance perturbation, the second largest perturbed odd eigenvalue is at most

    c=v_+² sqrt(.257−(ν/mu)²)+z,

where z bounds ||diag(b) E diag(b)/n²||. All negative odd eigenvalues have magnitude ≤z. When L>c, Temple's inequality bounds the top odd eigenvalue by H+R²/[D(L−c)]. Indeed (λ₁−λ)(λ−c)≤0 at all eigenvalues except possibly the leading one, where it is zero. Its expectation in the normalized trial gives (λ₁−Rayleigh)(Rayleigh−c)≤variance, and the variance is at most the squared residual at .5. Combine with the previous even operator cap and z. The true top eigenvalue is also ≥L, which supplies a stronger positive floor for every even paired trace. For the Gaussian high tail use |B|, as justified in path-assignment-dual.md. This reasoning only uses symmetry at the real stochastic endpoint.
