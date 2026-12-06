# Full angular amplitude for centered complex elementary symmetric polynomials

For every n≥1, every centered complex vector z with Σ|zᵢ|²=n, and every degree 0≤k≤n,

    |e_k(z)|² ≤ 1.750710 binom(n,k).

Set r²=k/(n−k) and s=k(n−k)/n in the interior. Write x_i(θ)=|1+r exp(iθ)z_i|²/(1+r²)−1=u_i+b_i cos(θ−φ_i) with b_i≥0. Then Σx_i=0 and Σb_i²=4s. The companion centered-esp-angular.md bounds the saddle-circle product Q by f(√A), where A=Σx_i² and f(t)=√(1+t)exp(−t/2).

The function g(v)=f(√v) is decreasing and convex for v≥0. Its derivative, extended continuously to 0, is −exp(−√v/2)/(4√(1+√v)). Drop the nonnegative x_i² for coordinates with b_i=0 and put λ_i=b_i²/(4s) for all others. Weighted Jensen gives

    Q ≤ Σ_i λ_i f(2√s |u_i/b_i+cos(θ−φ_i)|).

The phase shift disappears upon angular integration. Symmetry and monotonicity for offsets ≥1 reduce the bound on the integral to the same scalar problem as previously, now with radius 2√s. The squared prefactor is bounded by √(2πs)exp(1/(12s)). For s≥512 the proof in centered-esp-uniform.md applies verbatim with R=2√s and √(π/2) in place of √π in the final constant. Its upper enclosure is 1.651802. For s∈[1/2,512], 964 contiguous rational intervals yield 1.750710. Orders 0 and n follow by the product AM–GM bound. Run `node centered-esp-full-amplitude.js` to reproduce the enclosed maxima in every range.

## Degree-specific bounds

Let N=Σ|z_i|². The power sums p_j=Σz_i^j obey p_1=0. Newton's identities give |e₂|≤N/2 and |e₃|≤N^(3/2)/3. The identity 8e₄=p₂²−2p₄ has coefficients of modulus one in the ordered double sum with terms z_i² z_j², hence |e₄|≤N²/8. From 30e₅=Σz_i⁵−5Σ_{i≠j}z_i³z_j² and x_i=|z_i|²/N one obtains

    |e₅|/N^(5/2) ≤ Σ_i x_i √x_i(5−4x_i)/30 ≤ √(5/12)/9.

For degree six, expand ∏[(1+tz_i)exp(−tz_i)], which equals ∏(1+tz_i) by centering. The absolute one-coordinate coefficients in positive degree j≥2 are (j−1)/j!, and the degree-one coefficient vanishes. The four degree-six patterns give upper contributions Σx_i³/144, Σ_{i≠j}x_i²x_j/16, Σ_{i<j}(x_ix_j)^(3/2)/9, and Σ_{i<j<l}x_ix_jx_l/8. Bound each (x_ix_j)^(3/2) by (x_i²x_j+x_ix_j²)/2. For P_j=Σx_i^j this yields

    |e₆|/N³ ≤ 1/48 + P₂/18 −5P₃/72 ≤ 23/720.

The last bound uses P₃≥P₂² and the maximum of the resulting quadratic at P₂=2/5. The case N=0 is immediate. These degree-specific bounds apply at the stated degree before using the Gaussian moment identity. They can be used wherever smaller than the full angular factor.

The predecessor universal estimate and Han–Niles-Weed, Theorem 1.1 (https://arxiv.org/abs/2607.23836), supply context. This envelope and its arithmetic receipt are auxiliary results for the original A085807 problem.
