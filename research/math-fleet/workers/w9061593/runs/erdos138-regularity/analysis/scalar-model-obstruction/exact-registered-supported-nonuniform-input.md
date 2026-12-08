# Genuine obstruction inside the exact Erdős 138 H2 supported indicator

Fix k≥6. Let s=max(2, k−2 if k is odd and k−1 otherwise) and n=s−2≥1. For arbitrarily large M there is an actual two-color input in the registered prime host and satisfying its nonuniformity hypothesis, together with positive-density heavy sixth-Freiman frequency marks with no positive global scalar multiaffine agreement. This distinguishes the failure of a particular model of the selected marks from the density-increment conclusion of H2. It does not rule out other heavy selectors of the very same input.

## Keeping the two signed blocks inside the exact host

Use N≥32 divisible by 8 and a prime 100N²<p<200N² (Bertrand). Put M=(p−1)/2, so 2M<p≤4M. The physical block V now consists of 1+a+6Nb with 0≤a,b<2N. Its span is (2N−1)(6N+1)<12N². Use increments h=u+6Nv with 0≤u<N and N/2≤v<N restricted to multiples of 4. There are N²/8. Neither no-carry nor no-wrap is affected by translation of V; all Fourier coefficients simply acquire a common unit phase. In the sine/cosine formula from genuine-heavy-digits-every-order.md, the parameter 2·6Nv/p belongs to (3/100,3/25), and the b-sum has norm at most 1/sin(3π/100)<12. For example sin(3π/100)≥(3π/100)−(3π/100)³/6>1/12. The a-sum still has norm ≥N/2, and N−12≥N/2. Thus the same lower bound N²/(8p) for the combined cosine/sine coefficient holds. The five bounded nonnegative functions give one weight f supported in V on at least N²/40 marked directions with |H_f(h,v)|≥N²/(80p). Both the density of this set and the coefficient magnitude exceed 2⁻¹⁵.

Let r=floor(p/4), and put f₀(x)=f(x)−f(x−r). Its sum is zero and |f₀|≤1. The two supports and the maximum chosen positive first increment are separated since span(V)+max h<18N²<r. Also 1+r+span(V)<M for all the chosen N, so f₀ is supported in the genuine integer host [1,M]. Its first product at the selected directions is everywhere nonnegative. For 4|v the phase factor 1+e_p(−vr) has norm ≥1: write p=4r+t with t=1 or 3, and then e_p(−vr)=exp(2πivt/(4p)) is within angle π/3 of one. All genuine first coefficients and masses thus retain the common lower bound 2⁻¹⁵.

Starting from η₁=d₁=2⁻¹⁵ and propagating η_{j+1}=η_j²/2, d_{j+1}=d_jη_{j+1} gives η_n≥2^(−8·2ⁿ) and d_n≥2^(−16·2ⁿ). Indeed −log₂η_j=16·2^(j−1)−1 and summation gives the density bound.

## Centering only on the original interval

Independently select each x in [1,M] with probability (1+f₀(x))/2. Write B for the resulting subset and α=|B|/M, and extend the coloring arbitrarily outside [1,M]. The field-valued input is F_B=1_[1,M](1_B−α), exactly the balanced color indicator in the upstream H2 statement, identifying F_p with Fin p. E α=1/2 and Var α≤1/(4M). After removing at most (3ⁿ−1)p^{n−1} bad directions, at least (d_n/2)pⁿ true marks have disjoint cube vertices for large p. At every such h the expected coefficient with centering 1/2 is 2^(−2ⁿ) times the original signed coefficient (and all factors have zero expectation outside the host). Each realization changes by at most 2ⁿ|α−1/2| when genuinely recentered. Thus the expected magnitude on every such h is at least c_n/2 for all sufficiently large p, where c_n=2^(−2ⁿ)η_n≥2^(−9·2ⁿ).

As in centered-color-class-in-every-order.md, averaging yields one B and a marked set T of density at least c_n d_n/8≥2^(−27·2ⁿ) at which the same genuine digit Fourier coefficient has magnitude at least c_n/4≥2^(−10·2ⁿ). All separate sixth-order laws and the original incidence bound ≤N p^{n−1} persist. This new choice of primes still gives N≍sqrt(p) and hence vanishing ambient scalar agreement.

## The registered nonuniformity threshold itself is met

Write G_h(x) for the true real n-fold multiplicative derivative of F_B. The normalized s-fold cube average equals the mean of the normalized quadratic energies of G_h. Finite Fourier orthogonality gives each such quadratic energy as the sum of the fourth powers of all its Fourier magnitudes. Keeping just the one certified frequency at each h∈T gives a normalized cube average of at least

  (2^(−27·2ⁿ))·(2^(−10·2ⁿ))⁴ = 2^(−67·2ⁿ).

The exact normalized H2 threshold is [1/(4096(k+1)³2^k)]^(2^s). Since k≥6 and 2^s=4·2ⁿ, it is at most 2^(−72·2ⁿ), strictly below the proved value. Multiplication by p^(s+1) recovers the unnormalized upstream cube sum. Finally all lower thresholds on the input M, including θ⁻¹≤θM^θ, hold by choosing N sufficiently large for this fixed k. Thus even the precise color, host, prime and nonuniformity hypotheses do not force the stronger global-scalar conclusion about an arbitrary marked heavy selector. The original H2 theorem asks for a density increment on a progression and is compatible with this construction.
