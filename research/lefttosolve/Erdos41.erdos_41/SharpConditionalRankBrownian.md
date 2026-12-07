# Exact angular resolution of harmonic-rank Brownian paths in the fourth moment

Let a_i be increasing positive integers forming an ordinary B₃ row, with a_i≤D i³. Consider deterministic moving rank windows M<i≤N, integer M≥1, and put

    L=Σ_(M<i≤N) 1/i,     c_i=(iL)^(−1/2).

Assume L→∞ and L=o(M); in particular M→∞. Take the linearly interpolated partial-sum path of c_i e(a_iθ) with e(x)=exp(2πix) and time parameter Σ|c_i|². For 0<ℓ≤1, let θ be uniform on an arbitrary translated interval of length ℓ in the unit circle, allowing the interval and its length to change with the window.

**Theorem.** The path laws converge uniformly in the interval center to standard proper complex Brownian motion in W₄ for the uniform norm if and only if

    ℓ M L² → ∞.

Uniform W₄ convergence just for the scalar endpoint already implies this condition. Thus for N=M^s, fixed s>1, the critical angular length is 1/(M(log M)²) up to a constant. This fourth-moment threshold is conditional on a cubic cap; no bounded-cubic row is constructed. The interval-conditional convergence claimed here is of order four. The unconditioned full-circle W₆ result and the quantitative scalar bound appear in [QuantitativeOctaveIncidences.md](QuantitativeOctaveIncidences.md).

## A localized scalar estimate

For a general finite B₃ array of positive frequencies with squared coefficient norm one, denote the smallest frequency by A₀, maximal physical-octave squared mass by b, and put Q=Σ|c_a|⁴. Define the short-pair charge

    V_H=Σ_(0<|a−a'|≤4H) |c_a c_a'|.

Let p be any trigonometric polynomial with frequencies in [−H,H] and ||p||₂=1. Work on the circle with probability |p|² dθ. Its Fourier coefficients have absolute value ≤1, and vanish outside [−2H,2H]. The following asymptotic hypotheses suffice for a proper complex Gaussian scalar limit and matching fourth moment, uniformly in such p:

    b + V_H + H Q + H/A₀ → 0.                                      (1)

The same conclusion holds for fixed linear combinations of increments in energy time, with their corresponding variances. Indeed bounded scalar multipliers on disjoint consecutive groups change the parameters only by bounded factors, after normalization provided the limiting variance is positive. At vanishing variance the L² estimate below suffices.

For any coefficient subgroup I of energy v, let Q_I=Σ_I |c_a|⁴ and V_I be its own short-pair charge at range 4H. Write Z=Σ_I c_a e(aθ). At each fixed nonzero integer discrepancy d, the absolute weighted sum of *primitive* ordered four-tuples a+b−u−v'=d, meaning neither positive site equals a negative site, is at most 2Q_I. With any one coordinate fixed, the other three form a proper signed row with at most two ordered realizations by B₃. This includes equal positive or equal negative sites. Apply the four-factor arithmetic-geometric mean inequality and sum the four coordinate fourth powers. For nonprimitive tuples the deletion of an equal cross-role pair leaves a positive site difference. Over all 0<|d|≤4H the total of these terms is ≤4v V_I. Hence

    ∫ |p|² |Z|⁴ ≤ 2v²+C(H Q_I+v V_I),      ∫ |p|² |Z|² ≤ v+V_I.   (2)

The first term uses exact B₂ pairings at discrepancy zero; constant or repeated-site terms are included. For the full array the centered fourth moment at zero frequency is 2−Q. In particular the absolute error of its localized fourth moment from 2 is ≤Q+C(HQ+V_H), uniformly in p. See also the pinned combinatorial parts [PrimitiveQuadDegree.lean](finite-packing/PrimitiveQuadDegree.lean) and [PrimitiveQuarticMass.lean](PrimitiveQuarticMass.lean).

Break the frequencies into consecutive groups of squared energy at most 2β by ending each nonfinal group when its energy reaches β. Choose β→0 slowly enough that (b+V_H+HQ+(H/A₀)²)/β→0 and β≥b. Write A for the first frequency of a group, U=Re Z, S for preceding real partial sums. Under unweighted Lebesgue Parseval, the high-frequency tail of p exp(itS) above A/3 in absolute frequency has norm

    ≤ C [H/A + |t|√(b+V_H)].

Indeed ||p'||₂≤2πH. The diagonal in ||p S'||₂² (upper-bound the derivative by that of the preceding complex sum) is O(bA²) by the geometric octave decomposition. Its off-diagonal terms have gaps ≤2H and are bounded by C A² V_H. The complex-valued test p exp(itS) is legitimate after choosing either placement of conjugations in the L² product. For large arrays H<A/10, so the frequencies of pU all lie outside the low interval. Thus the linear Taylor scalar product is bounded by the displayed tail times ||pU||₂≤√(v+V_I).

For the centered quadratic term W=U²−v/2, the low frequencies of pW come only from nonzero differences a−a' with magnitude ≤A. In the expression for their squared norm, terms with the same difference contribute at most C b v. Indeed a≠a' with |a−a'|≤A and a,a'≥A must lie in the same or neighboring dyadic octaves, and nonzero ordered differences are unique by B₂. For distinct differences D,D' to interfere after convolution with the Fourier coefficients of p one needs 0<|D−D'|≤2H. For each (D,D') the sum of absolute products of the shifted p coefficients is at most ||p||₂²=1 by Cauchy, even after restricting the output frequency to the low interval. The same primitive and cancelled four-site accounting as in (2) now applies. Consequently

    ||low(pW)||₂² ≤ C[bv+HQ_I+vV_I],
    ||pW||₂² ≤ C[v²+HQ_I+vV_I].

Pair the low part with p exp(itS) of L² norm one, and the high part with its tail bound. Taylor expansion through degree two is justified since, by (2),

    ∫ |p|² |U|³ ≤ C √(v+V_I) √(v²+HQ_I+vV_I).

The disjoint groups satisfy Σ v=1, ΣQ_I=Q, ΣV_I≤V_H, Σv²≤2β, and their number is ≤1+1/β. Hence the sums of linear errors are O_t((H/A₀+√(b+V_H))√((1+V_H)/β)). The sums of low quadratic errors are O_t(√((b+HQ+2β V_H)/β)); the high quadratic errors are at most O_t((H/A₀+√(b+V_H))√((2β+HQ+2β V_H)/β)). Third-order errors sum to O_t(√((1+V_H)(2β+HQ+2β V_H))). All tend to zero for the choice of β. The Gaussian Taylor error sums to O_t(β). Telescoping the characteristic functions proves the scalar statement; rotation and the Cramér–Wold device give the complex and finite-dimensional assertions. No weighted martingale or doubling condition on |p|² is required.

## A cap estimate for the two-site charge

For an ordinary cubically bounded B₃ row the total number of positive ordered site differences of magnitude at most R is O_D((1+R)^(2/3)) over the entire infinite row. Indeed |A∩[1,R]|≳_D R^(1/3). For each ordered x−y in (0,R] append each of these old sites z, omitting z=y and, if desired, z=x. Then x+z−y∈[1,2R] is proper. Every integer label has at most two ordered such presentations by B₃. Divide by the number of choices for z; bounded R is covered by B₂ uniqueness of every positive gap. The same estimate holds with both gap signs.

For the harmonic array, b=O_D(1/L) because each physical octave meets O_D(1) rank octaves by a_i≍_D i³. The lower inequality follows by counting unordered triple sums of the first i sites. Also

    A₀≳M³,       Q≤C/(M L²),       V_H≤C_D(1+H)^(2/3)/(M L).

If H=o(M L²) and L=o(M), all four quantities in (1) tend to zero (use H→∞ when needed). These bounds are independent of the center of a translated weight.

## Fourth-moment tightness on shrinking intervals

Use q_H proportional to the degree-(H−1) Dirichlet polynomial Σ_(0≤j<H)e(jθ), normalized by ||q_H||₄=1. Then |q_H|⁴ has integral one, is the squared modulus of the normalized polynomial p=q_H² of bandwidth 2H, and is a nonnegative Jackson-type approximate identity at angular scale 1/H. The standard bound |Σ e(jθ)|≤min(H,C/||θ||) and integration of its central portion give ||Σ e(jθ)||₄⁴≍H³. Thus the mass outside angular distance t/H is O(t^(−3)) for t≥1, uniformly after translation.

We need maximal, rather than only fixed-increment, control. For each consecutive block I with energy v, apply the periodic Carleson–Hunt maximal partial-sum inequality in Lebesgue L⁴ to q_H Z_I. Multiplication by q_H can change which Fourier terms appear below a cut t only when the input frequency lies within H of the cut. Pointwise this difference is bounded by

    2 sup_u |projection_(≤u) q_H| · sup_x Σ_(a∈I, |a−x|≤H) |c_a|.

This follows by expanding the projection as Σ_a c_a e(aθ) projection_(≤t−a) q_H and subtracting q_H times the truncated Z_I. The L⁴ norm of the first supremum is bounded by an absolute constant by Carleson–Hunt. Every length-2H interval contains O((1+H)^(1/3)) B₃ sites, by counting all of their distinct unordered triple sums in a length-6H interval, independently of the interval's location. Therefore the second factor is O((1+H)^(1/3)/√(ML))=o(1) when H=o(M L²), L=o(M). Denote this last error by e_M, uniform in I and the translation of q_H. We conclude

    ∫ |q_H|⁴ max_(prefix of I)|Z_prefix|⁴
        ≤ C [v²+HQ_I+vV_I+e_M⁴].

For a fixed uniform energy-time mesh of K intervals, split at the closest rank boundaries; the two endpoint interpolation terms per cell cost o(1) for fixed K and all arrays. The sum of v² over cells is O(1/K+max c_i²), Σ Q_I≤Q and Σ v V_I≤V_H. It follows that the limsup fourth mean of the uniform error between the true path and its K-mesh interpolation is O(1/K). For any fixed mesh, the localized finite-dimensional laws converge to the Brownian evaluations in W₄: (2) and convergence of their fourth moments give uniform integrability for each coordinate, hence also the finite-dimensional maximum. Brownian grid interpolations converge in W₄ in uniform norm by the usual maximal inequality. Let K increase after the row limit. This proves uniform W₄ path convergence for the translated |q_H|⁴ weights.

Given ℓML²→∞ choose an integer H with Hℓ→∞ and H=o(ML²). Uniform interval densities are obtained from mixtures of the translated |q_H|⁴ weights. For any interval I of length ℓ, enlarge it by t/H on both sides with t→∞ so slowly that t/(Hℓ)→0, capping enlargement at the whole circle if necessary. Pointwise on I the convolution 1_(I_enlarged)*|q_H|⁴ is at least 1−O(t^(−3)), and its total mass is at most (1+o(1))ℓ. Thus the normalized enlarged mixture dominates (1−o(1)) times the desired uniform interval probability and its total mass is one. This gives total-variation approximation for bounded tests, and domination transfers the uniform integrability of fourth path suprema. The estimates are uniform in the interval position.

## Why the angular threshold is necessary

Suppose on a subsequence ℓML²≤C. Choose T=floor(min(ML²,1/(2ℓ))), so T≍_C ML², Tℓ≤1/2 and T=o(M³). On the circle mix uniform length-ℓ intervals with a normalized Fejér law of bandwidth T centered at zero. The resulting probability density w has Fourier coefficients

    w_hat(d)=(1−|d|/T)_+ sinc(πdℓ).

They are nonnegative and are bounded below by an absolute positive constant on |d|≤T/2. Also ||w||_∞≤T. Let k_B=|Σ_(0≤j<B)e(jθ)/B|² with integer B between 100(D+1)M³ and 101(D+1)M³. The w-mean of k_B is ≤T/B→0. Every four-point discrepancy of sites in M<i≤2M has magnitude ≤32DM³, so the product w k_B has Fourier coefficient ≥cT/B on that entire range: sum over |d|≤T/2 using w_hat(d)≥c and k_B_hat(f−d)≥1/(2B). All its other Fourier coefficients are nonnegative. Eventually N≥2M since L→∞. Nonnegativity of the harmonic coefficients and the full fourth Fourier expansion now show

    ∫ w k_B |F|⁴ ≥ (cT/B) (Σ_(M<i≤2M) (iL)^(−1/2))⁴
                  ≥ c_D T/(M L²) ≥ c_(D,C)>0.

If the full scalar laws under all translated uniform length-ℓ intervals converged in W₄ uniformly in the center, their fourth powers would have uniformly integrable tails, also for every mixture of such interval laws. This contradicts the last display because 0≤k_B≤1 and its w-mean vanishes. The proof includes the contribution of all later frequencies with no cancellation loss, through positivity of the Fourier coefficients of the product kernel.

The assumption L=o(M) is part of this equivalence. Neither subcritical angular intervals nor higher conditional moments are covered by the stated W₄ result. For the maximal Fourier inequality see Carleson and Hunt's periodic Fourier partial-sum theorem, for example [Michael Lacey, Carleson's Theorem: Proof, Complements, Variations](https://arxiv.org/abs/math/0307008).
