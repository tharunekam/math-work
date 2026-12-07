# A quantitative Sidon central limit bound and a converse for nonnegative cubic-rank weights

For positive finite B₂ frequencies a and complex coefficients c_a of squared norm one put

    F(θ)=Σ c_a e(aθ),    b=max_l Σ_(2^l≤a<2^(l+1)) |c_a|²,    δ=√b.

For every real t, with θ Haar uniform on the circle,

    |E exp(i t Re F) − exp(−t²/4)| ≤ C[(t²+|t|³)b^(1/4)+t⁴ b^(1/2)].

In particular the Kolmogorov distance of Re F to N(0,1/2) is O(b^(1/16)), uniformly under all constant rotations of F. The qualitative complex Brownian path statement, in the clock Σ|c_a|², was already established in [SidonThinOctaveBrownian.md](SidonThinOctaveBrownian.md), in W₄ for B₂ and W₆ for B₃. The present estimate allows the contiguous, untrimmed bands to be kept in the characteristic-function computation.

## A blocking proof with no unused frequencies

Write β=δ and break the increasing sites into consecutive groups, ending each at the first site attaining β cumulative squared coefficient mass in the group. The group masses v_j are at most 2β since each site has mass ≤b. There are at most 1+1/β groups. Let U_j be the real part of its Fourier polynomial, S the preceding real partial sum, and A₀ the first frequency of this group. The phase f=exp(itS) has L² derivative norm ≤C|t| A₀ δ. To see this, the preceding integer frequencies are <A₀. In each consecutive backward dyadic interval ending at A₀·2^(−j) their total squared coefficient mass is ≤2b, as each interval meets at most two standard octaves. Add the derivative norms in square by Parseval, then use the Lipschitz bound for exp(itS). Thus the Fourier tail of f on |d|>A₀/2 has L² norm ≤C|t|δ. The positive minimum frequency also handles A₀=1.

We have E U_j=0, E U_j²=v_j/2, and ||U_j||₄≤2^(1/4)√v_j by B₂. All frequencies of U_j are outside the above low interval. Hence |E fU_j|≤C|t|δ√v_j. For V_j=U_j²−v_j/2 its low spectrum consists only of nonzero differences of two group frequencies. Each nonzero *ordered* difference has a unique pair in a B₂ set. A pair a,a'≥A₀ at distance ≤A₀/2 belongs to the same or neighboring octaves, so

    ||projection_(|d|≤A₀/2) V_j||₂²
        ≤ C Σ_a |c_a|² Σ_(|a'−a|≤A₀/2) |c_a'|² ≤ C b v_j.

The term with a'=a has already been removed by centering. The full ||V_j||₂≤C v_j. Pair with f in low and high frequencies to get |E f V_j|≤Cδ(√v_j+|t|v_j).

Expand exp(it U_j) through its quadratic term and compare the scalar factor with exp(−t²v_j/4). The absolute errors consist of |t| times the linear bound, t²/2 times the centered quadratic bound, O(|t|³v_j^(3/2)) and O(t⁴v_j²). In the telescoping expression the remaining Gaussian factors are ≤1. Use Σv_j=1, Σ√v_j≤√(1+1/β), Σv_j^(3/2)≤√(2β), and Σv_j²≤2β. This proves the stated bound. The one-dimensional Esseen smoothing inequality integrates the bound against dt/|t| up to T=b^(−1/16) and adds O(1/T), proving the distance estimate.

## Conditioning on an earlier angular observable

The proof also controls E[g exp(it Re F)]−E[g]exp(−t²/4). For a periodic complex g with |g|≤1 and ||g'||₂ finite, its absolute value is at most the preceding bound plus

    C (|t|+t²) b^(1/4) ||g'||₂ / a_first,

where a_first is the first nonzero-weight frequency. In the proof replace exp(itS) by g exp(itS). Its low pairing bounds are unchanged since the test is still bounded by one. Its high Fourier tail gains at most C||g'||₂/A₀. In a group of mass v this is paired against O(√v) for the linear term and O(v) for the quadratic term. The sum of these extra bounds is O((|t|+t²)√β ||g'||₂/a_first). Indeed each nonfinal group has mass at least β, while every physical octave has mass at most b. When b≤1/16 this forces its last frequency to be at least twice its first, and all subsequent group starting frequencies therefore grow by at least a factor two. For b>1/16 there are at most five groups, so Σ 1/A₀≤5/a_first regardless of their spacing. The extra term of order |t| allows correlation of g with the first group.

For bounded continuous g on the circle, approximate in L¹ by smooth functions, then use the same approximation for the indicator of any fixed Lebesgue measurable E. If E has positive measure, the thin-octave path convergence therefore holds with θ uniformly distributed on E. For finite-dimensional laws use real projections of step weights in energy time; their octave mass remains small, and a vanishing total variance can be treated by L² directly after conditioning. Tightness on E follows from unconditional tightness divided by its measure. The W₄ and W₆ conclusions under B₂ and B₃ follow from unconditional uniform integrability of the full path norm, as proved in SidonThinOctaveBrownian.md. The finite-dimensional characteristic factorization also permits varying bounded g of derivative norm O(a_first), for example any bounded Lipschitz test of finitely many earlier ℓ²-unit Fourier polynomials: all their frequencies ≤a_first give the derivative bound by Parseval. No fixed rank gap before a dispersed future packet is required.

For each deterministic sequence of finite arrays with b→0, at almost every one fixed angle θ the corresponding normalized paths enter every nonempty open subset of C₀([0,1];ℂ) infinitely often. In fact, real planar Brownian motion with the chosen variance has support all that path space. For any member O of a countable base, condition on the event E that only finitely many paths enter O. If |E|>0, eventual nonmembership forces those conditional probabilities to tend to zero by dominated convergence, whereas the conditional Brownian limit gives a positive liminf by the open-set bound. Countable intersection proves the assertion. The exceptional angular set may depend on the chosen deterministic window sequence. In particular, on a single hypothetical cubic-capped B₃ row, this applies along every prescribed deterministic family of moving harmonic rank windows with log(N/M)→∞.

## Local sixth moments with two unrestricted partners

Now assume the frequencies form a true B₃ set. For any measurable test 0≤K(θ)≤1 of mean u, define x=u+b^(1/16). For 0<x≤1/2,

    ∫ K |F|⁶ ≤ C x (log(e/x))³.

For larger x use 6. Introduce an independent uniform phase U and put Y=Re(UF). Its real Kolmogorov error is still O(b^(1/16)) since the bound holds for every rotation. If G has law N(0,1/2), the B₃ sixth pairing bound gives E Y⁶=(5/16) E|F|⁶ ≤ (5/16)·6 = E G⁶. For any M≥1 the expectations of min(Y⁶,M⁶) and min(G⁶,M⁶) differ by at most C M⁶ b^(1/16), by integration of two-sided tail probabilities. Thus

    (5/16)∫ K|F|⁶ ≤ M⁶ u + C M⁶ b^(1/16) + E(G⁶−M⁶)₊.

Choosing M a sufficiently large constant times √log(e/x) gives the assertion. In particular small exceptional angular sets cannot carry substantial sixth mass when the input's octave mass is dispersed. For two more B₃ Fourier polynomials G₁,G₂ of squared coefficient norm one on the same row, Hölder and their sixth bounds give

    ∫ K |F G₁ G₂|² ≤ 6^(2/3) (∫ K |F|⁶)^(1/3).

No dispersion assumption is imposed on the partners.

Let P be an arbitrary translate of a rank-r integer progression with nonzero integer directions q_i, side lengths L_i≥1, box volume V=∏L_i, and L=max L_i. Nonproper boxes are allowed. Let f_a≥0, g_b≥0 and h_c≥0 be ℓ²-unit arrays on the row, with octave mass b calculated for f only. The total weighted count T_P=Σ_{±a±b±c∈P} f_a g_b h_c, with any fixed three role signs, satisfies

    T_P ≤ C_r √V [x log³(e/x)]^(1/6),    x=L^(−1)+b^(1/16)≤1/2.

With no smallness assume simply T_P≤C_r√V. To prove this, put k_m(θ)=|Σ_(0≤j<m)e(jθ)/m|² and K=∏ k_(2L_i)(q_iθ). This lies in [0,1], its mean is at most 1/(2L), and its Fourier coefficients are nonnegative. For any two output values in P fix any box coordinates for each. Their difference ∑ d_i q_i has |d_i|<L_i, giving a K coefficient at least ∏(1/(4L_i))=4^(−r)/V. Fourier expansion of the square of the signed product polynomial now gives ∫K |F G₁ G₂|²≥4^(−r)T_P²/V. Reflection of individual role polynomials leaves their moduli unchanged for real nonnegative weights. Repeated sites are included. The same upper bound applies to any subcollection of the displayed nonnegative terms.

There is a six-site version that counts an entire discrepancy range at once. Let f^(j) be six nonnegative ℓ²-unit arrays on the finite B₃ row and choose arbitrary signs. The total weighted six-site count of ±a₁±…±a₆ in an arbitrary translated P is at most

    C_r V ∏_(j in J) [x_j log³(e/x_j)]^(1/6),   x_j=L^(−1)+b_j^(1/16)≤1/2,

where J is any collection of dispersed roles, with octave mass b_j. The other roles may be completely concentrated. Multiply the Fourier product by K and by the character translating P back to its box origin, and integrate. Its Fourier expansion is nonnegative term by term after the translation, because K has nonnegative coefficients, each ≥4^(−r)/V on the translated box referred to its origin. Bound the absolute integral by Hölder with six factors in the measure Kdθ, using the localized moment for each dispersed role and the B₃ sixth bound on the others.

In particular, suppose disjoint collections of signed three-site records are assigned to any number of bins, each bin a translate of the same box with side lengths L_i and directions q_i. Write T_j for the weighted mass assigned to bin j with one fixed triple of ℓ²-normalized role arrays. The bins may depend on the assigned shells and may even overlap as sets of output values. Every pair of records assigned to the same bin has output difference in the common difference box. Different bins give disjoint sets of ordered record pairs. Thus the sum Σ_j T_j² satisfies the same upper as T_P² above, up to a fixed r-dependent constant, regardless of the number or placement of bins. For one spread factor present on both sides of the comparison the saving is [x log³(e/x)]^(1/3). Intersecting or repeated sites are counted by the positive polynomial, so no distinctness adjustment is needed for an upper bound.

A finite calibration shows that uniform savings cannot beat √b per dispersed role. Take a large n-site ordinary B₃ block of diameter O(n³), for example an integer lift of a finite Bose–Chowla chart, translated to a single large physical octave. Append J−1 single sites in distinct higher octaves, choosing each greater than four times the previous maximum; the number of copies of the new site in any equal triple must agree and the old B₃ condition then applies. A dispersed role puts energy 1/J on the block with equal coefficients and 1/J on each extra site. Each other role has its entire mass uniformly on the block. For six-plus signs and a box containing the sixfold sum of this block, V=O(n³), the all-block contributions alone give ≥c V b^(s/2) for s dispersed roles and b=1/J. The same conditional example can be implemented inside *any* infinite cubic-capped B₃: choose the J−1 old anchors in separate octaves, then a much later rank octave [n,2n) having Ω_D(n) sites in one physical octave, which exists by the two-sided cubic span estimates below. This calibration does not assert existence of such an infinite row.

One formulation concerns the vector of anchor incidences d_a=Σ_(±a±b±c∈P) g_b h_c, with fixed partners. If ||d||₂≥ε√V while L→∞ then some physical octave carries ≥c_(ε,r)>0 of Σd_a², by applying the result with f=d/||d||₂. This conclusion concerns the same P and the same two partners across the anchors. A count of twelve-site pairs of patterns with different translates in every shell need not meet these conditions.

## Exact scalar criterion under a cubic cap

Assume a_1<a_2<… is a B₃ row with positive integer frequencies and a_i≤D i³. Consider normalized finite nonnegative coefficient arrays indexed by rank and require c_i≤B/√i with fixed finite B. This automatically holds with B=1 for nonincreasing arrays of squared norm one. Write w=max_j Σ_(2^j≤i<2^(j+1)) c_i². Then the following three statements are equivalent along any sequence of these arrays:

1. w tends to zero.
2. The scalar sum converges weakly to a proper circular complex Gaussian of variance one.
3. The paths in cumulative coefficient-energy time converge to standard circular complex Brownian motion in W₆ for the uniform norm.

Indeed B₃ packing gives a_i≥c i³ for i sufficiently large by counting unordered triples up to 3a_i. Every physical octave therefore meets only O_D(1) rank octaves, and each rank octave meets only O_D(1) physical octaves. Thus w→0 implies the thin-octave criterion cited above, which gives (3) and hence (2). Equivalently the new characteristic-function error has b≤C_D w. For arbitrary moving rank windows M<i≤N take c_i=i^(−1/2)/(Σ_(M<j≤N)1/j)^(1/2). Every rank octave carries O(1/log(N/M)) energy as N/M→∞. In particular the real characteristic-function rate at fixed t is O_(t,D)((log(N/M))^(−1/4)) on every such window.

Conversely, weak Gaussian convergence and the B₃ bound E|F|⁶≤6 equal to the limiting moment force uniform integrability of |F|⁶. This also implies convergence of fourth moments, and the B₂ identity E|F|⁴=2−Σ c_i⁴ forces max c_i→0. If w≥ε on a subsequence, a witnessing rank octave n≤i<2n must therefore have n→∞. The cap on coefficients implies Σ_oct c_i ≥ ε√n/B and its physical frequencies lie in [1,8D n³]. Take m≥32(D+1)n³ with m≤33(D+1)n³. The coefficient of k_m at any difference of two triple sums of these frequencies is ≥1/(4m). All full-row sixth Fourier coefficients are nonnegative. Consequently

    ∫ k_m |F|⁶ ≥ (Σ_oct c_i)⁶/(4m) ≥ c_D ε⁶/B⁶.

But k_m∈[0,1] has mean 1/m→0, contradicting uniform integrability. This proves (2)⇒(1) directly for the full scalar, even if the test octave is far below the last frequency. For arbitrary complex arrays satisfying the same upper envelope, the equivalence applies to convergence uniform over all choices of coefficient phases: necessity follows by taking absolute weights, and sufficiency has no restriction on phase.

More generally for any finite B₃ arrays of nonnegative coefficients and no cap, weak Gaussian convergence forces uniformly over every fixed rank r and moving progression P of box volume V that Σ_(a∈P)c_a=o(V^(1/6)). For L→∞ apply the positive product kernel with side lengths 6L_i: all triple-sum differences in P have coordinates of magnitude <3L_i, so the same lower bound is ≥c_r(Σ_(a∈P)c_a)^6/V. Its mean tends to zero. If L is bounded, P has bounded size and max c_a→0. The coefficient condition c_i≤B/√i is needed only to obtain the rank-octave converse from this weighted concentration obstruction.

[Exact signed Fourier regression over sixty translated boxes](verify_six_role_fejer.py) · [Native integer receipt](receipts/six-role-fejer.json).

These inequalities are finite analytic or probabilistic limit statements with complete paper proofs. They provide no proof of existence or impossibility of a cubically bounded ordinary B₃ row.
