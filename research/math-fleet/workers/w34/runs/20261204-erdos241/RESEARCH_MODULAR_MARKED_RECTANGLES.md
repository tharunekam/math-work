# Spatially marked growing-modulus pair counts

Worker w34, Erdős 241. These are written consequences of `RESEARCH_MODULAR_CUBE_RATE.md`, whose finite modular-energy and independent-sidelobe inequalities supply the inputs.

Let A⊂[1,N] be an integer B3 set of m≥1 elements, q a positive integer, δ=qm/N, λ=m³/N, c_* the scalar length-one autoconvolution energy constant, and c_L=0.57463960715 the verified complex lower certificate used in the companion. Write F_w(θ)=Σ_(a∈A)w_a exp(2πiθa). Let U=1_[0,H]/H and E be the nonnegative unit-weight smoothed energy from that note.

## A finite estimate for all interval pairs

Assume λ=m³/N is bounded below by a fixed positive constant. The following finite estimate uses no convergence of empirical position measures. Write η=max(2/λ−c_*,0), ξ=η+δ^(2/7). For ξ sufficiently small and every pair of possibly moving intervals J,K in [0,1], let ν_(J,K)(r) be m⁻² times the count of ordered pairs (a,b) with a/N∈J, b/N∈K and a+σb≡r mod q. Let T_(J,K) be its mass and u_q uniform probability. Uniformly in J,K, their endpoint conventions, and σ∈{−1,1}, one has

     ||ν_(J,K)−T_(J,K)u_q||₁ ≪ m⁻¹+sqrt(ξ) log²(2/ξ).               (R)

Constants may depend on the fixed positive lower bound for λ. Thus a window containing a pair mass much larger than the right side has a conditionally uniform residue distribution. This statement is meaningful for growing q, even when fixed-width windows drift with N.

Here are the finite estimates. For any positive integer B≥2 with δB≤1, choose H=q ceil(N/(4Bq)). We may assume Bq/N≤1/4; if necessary restrict (R) to sufficiently small ξ, which ensures this condition for the eventual choice B=floor(ξ^(−3/2)). Then N/(4B)≤H≤N/(2B). All real normalized frequencies |s|≤B satisfy |Û(s/N)|≥2/π. This fixed lower bound suffices because the principal-reserved inequality from the modular cube-rate note has already subtracted c_*m⁴. Dividing by m⁴ and using the exact bound on E gives

     Σ_(h≠0) sup_(|s|≤B)|F_1(h/q+s/N)/m|⁴ ≪ η+B⁻¹+sqrt(δB).        (S)

For the rectangle smoothing, use the torus of circumference 2 to avoid identifying the endpoints of [0,1]. If J is an interval and J+u its circular translate by |u|≤1, their symmetric difference lies in a bounded number of intervals of length |u|, up to endpoints. In a real interval of length N|u| containing k labels, the binomial(k+2,3) distinct unordered sums with repetitions all lie in a length-3N|u| interval. Thus the empirical probability of the symmetric difference is O(|u|^(1/3)+1/m), uniformly in both endpoints. The normalized Fejér kernel of degree B is bounded by a constant times min(B,(Bu²)⁻¹) for 0<|u|≤1. Its integral against |u|^(1/3) is O(B^(−1/3)). Each interval indicator can therefore be replaced, in empirical L¹ on A/N, by a trigonometric polynomial of degree at most B and values in [0,1], with error O(B^(−1/3)+1/m). The sum of absolute Fourier coefficients is O(log(2B)), using the O(1/|k|) coefficients of an interval indicator. A length-zero or single-point window has only the possible O(1/m) endpoint error.

For the two smoothed factors, write z for the residue measure marked by exp(2πi(s a/N+t b/N)). Its hth discrete Fourier coefficient is m⁻²F_1(h/q+s/N)F_1(σh/q+t/N). Finite Parseval and Cauchy–Schwarz give ||z−ẑ(0)u_q||₁≤(Σ_(h≠0)|ẑ(h)|²)^(1/2). Cauchy–Schwarz in h and (S) bound this by O((η+B⁻¹+sqrt(δB))^(1/2)). Actual normalized frequencies in the period-two polynomial lie between −B/2 and B/2. Multiplying the two coefficient budgets and reverting to the original marks gives the upper bound

     O(B^(−1/3)+m⁻¹+log²(2B)·(η+B⁻¹+sqrt(δB))^(1/2)).

Finally take B=floor(ξ^(−3/2)). Then B⁻¹≪ξ^(3/2), δB≪ξ² from δ≤ξ^(7/2), and Bq/N=δB/m≪ξ². This proves (R). In particular the error tends to zero for every sequence with λ→2/c_*, δ→0, regardless of their relative rates. The conclusion estimates residues of pairs. It applies to an asymptotic maximum only subject to the displayed near-scalar-density hypothesis.

## Extension for arbitrary complex coefficient vectors

Take δ sufficiently small and fix the window |b|≤δ^(−1/6)/N. Define T(w)_h=sup_b |F_w(h/q+b)| on this window. For every vector v on A with |v_a|≤1 and support of size s≥1, the cube-rate note applied to the B3 subset supp(v) gives

     ||T(v)||_(ℓ⁴) ≤ [(2/c_L+O(δ^(1/3)))N]^(1/4) s^(1/4).

Indeed δ_s=qs/N≤δ, and its natural window contains the fixed one. The empty support has zero output. For arbitrary complex w define s(t)=#{a∈A:|w_a|>t} and v_t(a)=1_(|w_a|>t) times the phase of w_a, taking the zero phase to be zero on zero entries. Layer-cake gives w_a=∫_0^∞ v_t(a)dt. The pointwise triangle inequality under the supremum and Minkowski in finite ℓ⁴ now yield

     ||T(w)||_(ℓ⁴) ≤ [(2/c_L+O(δ^(1/3)))N]^(1/4)
                               ∫_0^∞ s(t)^(1/4) dt.

The displayed distribution integral specifies the Lorentz ℓ^{4,1} normalization used here. The estimate is uniform over all vectors and the individual frequency choices inside the grid windows. It requires neither scalar saturation nor an a priori upper bound on the individual coefficients.
