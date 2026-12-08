# Direct Freiman laws for relatively saturated genuine Fourier coefficients

Fix a prime p, let D:F_p→C have |D|≤1, and mark an ACTUAL normalized Fourier frequency φ(e) of the derivative D(x+e)overline{D(x)} at every selected e. Write w_e(x)=|D(x+e)D(x)| and let the actual spectral deficit be

    ε_e = E_x w_e(x) − | E_x D(x+e)overline{D(x)} e_p(−φ(e)x) |.

This compares with the true locally attainable mass, which may be arbitrarily small for a supported balanced input. No global near-unit threshold is required. Suppose a₁+…+a_h=b₁+…+b_h. Write A_j=Σ_{i≤j}a_i, B_j=Σ_{i≤j}b_i with A₀=B₀=0. Take ANY nonnegative weight W(x) bounded by every w_{a_j}(x+A_{j−1}) and w_{b_j}(x+B_{j−1}); in particular their pointwise minimum works. Put β=E W and gap(W)=β−max_{t≠0}|E W(x)e_p(tx)|.

If

    2h (Σ_j ε_(a_j)+Σ_j ε_(b_j)) < gap(W),

then the actual selected frequencies satisfy Σ_j φ(a_j)=Σ_j φ(b_j). If βp≥8, the simple sufficient condition is that each of the 2h deficits be strictly below β³/(64h²). In particular one can certify the original sixth-Freiman law with β³/2304. If all deficits vanish, two distinct positively weighted physical origins already suffice, with no lower bound on density. These claims are relative to the simultaneous paths for this actual additive equation. Large Fourier modulus alone does not give the saturation or guarantee a positive common path.

## Proof on the actual sites

Take U(x) to be the complex phase of D(x), using any unit at a zero. For every e the phase of the e-derivative can consequently be represented everywhere by U_e(x)=U(x+e)overline{U(x)}; multiplying by w_e restores the true derivative even at its zeros. Choose a unit phase c_e matching the complex argument of the marked Fourier coefficient, using any unit in case the coefficient is zero. The exact weighted squared distance is

    E_x w_e(x) |U_e(x)−c_e e_p(φ(e)x)|² = 2ε_e.

Along each of the two paths the genuine unit phases telescope to U(x+A_h)overline{U(x)}. The surrogate marked characters multiply on the two paths to constant phase multiples of e_p((Σφ(a_j))x) and e_p((Σφ(b_j))x) respectively. Since all modeled and actual phase factors have modulus one, telescoping the two products bounds their difference by the sum of the 2h individual phase errors. The square of that sum is at most 2h times the sum of their squares. Multiply by the common physical weight W and average. Translation preserves the normalized measure, and W lies under the corresponding translated w_e, so the squared-distance average is at most 4h times the sum of the 2h spectral deficits.

If the two frequency sums differ, this same average is at least 2 gap(W): expand |c e_p(ξx)−1|² and use the definition of the weight Fourier transform. This contradicts the strict numerical hypothesis. If W is positive at two distinct origins, no nontrivial character on the prime group has constant phase on its support, and strict triangle inequality gives gap(W)>0; there are only finitely many nonzero frequencies.

For a uniform finite lower bound, any nonzero character permutes p equally spaced unit phases. For any chosen target angle the arc of angular radius πβ/4 contains at most βp/4+2 sites. Since W≤1 and βp≥8, at least β/2 of its normalized mass lies outside the arc. There 1−cos(angle)≥1−cos(πβ/4)≥β²/8, using 1−cos(t)≥2t²/π² for 0≤t≤π. Optimizing the target phase therefore gives gap(W)≥β³/16, as claimed.

## Consequence for genuine higher derivatives

For an n-direction derivative of an original bounded function at a fixed tuple of n−1 coordinates, take D to be that actual partial derivative. All quantities above are observable from its real adjacent values and true chosen coefficients. A prescribed dense family of directions on which these tests pass for every balanced h-sum in every occupied coordinate fiber is already separately h-Freiman, on all those actual marks. The domain-uniform physical multiaffine results can then be applied simultaneously to all such saturated selectors, with constants depending on the support and dimension, independent of how small their Fourier amplitudes are. The contrapositive is also a certificate: any non-Freiman relation of actual marked modes forces a total defect of at least gap(W)/(2h) for every compatible physical W. This elementary argument uses no inverse theorem.
