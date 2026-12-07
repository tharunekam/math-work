# Arbitrarily slow dependence of bounded origin-shell observables

Let μ and Z be a modulation-equivariant Fourier field of a cubically bounded B₃ rank array as in [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md). The limiting physical mass obeys a u^(1/3)≤μ([0,u])≤b u^(1/3) on all sufficiently small u, for some a,b>0. This is the ordered cubic bound from below and local three-sum packing from above. μ is nonatomic. Use S_f(t)=|Z(exp(2πitx)f)|² for f of unit L²(μ) norm.

## One fixed bounded pair outside every integrable power

Given any positive rate η(T)→0, there exist two fixed bounded nonnegative observables F,G, each an absolutely summable nonnegative combination of clipped intensities of fixed, disjoint origin shells, such that

    limsup_(T→∞) [ (2/T) ∫_(T/2)^T |Cov(F,G∘U_t)|dt ] / η(T) = ∞.

The pair can simultaneously be chosen so its covariance belongs to no Lᵖ on the positive half-line for 1≤p<∞. Only the unmodulated intensities of a countable family of normalized shell indicators enter F,G. Their physical colors are disjoint. The statement does not assume mixing of the whole modulation action.

Choose c₀>0 sufficiently small that b c₀^(1/3)≤a/2. For r in the small-scale range the annulus [c₀r,r] has mass ≥a r^(1/3)/2. Choose radii r_j decreasing to zero with these annuli disjoint. Split every annulus into two pieces of equal μ-mass, with f_j and g_j their normalized indicators. On |ξ|≤1/(100r_j) and |t|≤1/(100r_j), all phases in A_(f_j)(ξ) and A_(g_j)(ξ+t) have real part ≥1/2. Thus ∫ |A_(f_j)(ξ)|⁴ |A_(g_j)(ξ+t)|² dξ is bounded below by one constant δ>0, independent of j and t in this range: each pair of equal-mass factors contributes its mass, and the three resulting factors multiply to at least (a/4)³r_j. In particular the principal tensor bound gives

    E[S_(f_j)(0)² S_(g_j)(t)] ≤ 2−δ    ( |t|≤1/(100r_j) ).

Their separate second moments are 2 and their means are 1. If K≥20/δ, replacing the first observation by min(S_(f_j)(0),K)² and the second by min(S_(g_j)(t),K) gives covariance at most −δ/2. Indeed the clipped joint expectation can only drop while independent product expectation drops by ≤10/K, using ES³≤6 and ES²=2. Denote these bounded scalar observations by L_j and R_j(t).

For nonnegative a,b∈ℓ¹ write F_a=Σ a_j L_j and G_b(t)=Σ b_j R_j(t). Both series converge uniformly in the essential-supremum norm for each time. Choose T_j=1/(100r_j), enlarge the requested rate to ε(T)=max(η(T),1/log(2+T)), and consider the continuous bilinear operators

    B_j(a,b)(t) = Cov(F_a,G_b(t))/ε(T_j),    t∈[T_j/2,T_j],

into L¹ on that interval with normalized probability measure. Their norms on positive unit vectors are unbounded since the pair of j-th unit vectors gives norm ≥δ/(2ε(T_j)). There must be a single fixed nonnegative a,b for which sup_j ||B_j(a,b)||₁=∞. Here are the complete category details. If all fixed positive pairs had finite bounds, the complete metric product ℓ¹_+×ℓ¹_+ would be the union over integers m≥1 of the closed sets on which every norm is at most m. By Baire one such set contains a relatively open product ball about a₀,b₀. For any positive unit vectors u,v take a fixed s>0 smaller than both radii. Bilinearity expresses s²B_j(u,v) as the alternating sum of values at the four pairs (a₀+su,b₀+sv), (a₀+su,b₀), (a₀,b₀+sv), (a₀,b₀). Each has norm at most m, yielding the impossible uniform bound 4m/s². Thus a fixed positive pair has the asserted unbounded ratio; its norms can be rescaled to ≤1.

Along a subsequence the mean absolute covariance then exceeds ε(T_j)≥1/log(2+T_j). For p≥1, Jensen on each of these intervals gives an integral of the p-th power at least (T_j/2)/(log(2+T_j))^p, tending to infinity. This works for every finite p with the same pair of observables. The covariance at an individual fixed pair need not be known to converge to zero. If the first clipped square is replaced by the same bounded observation and the second by Σ b_j S_(g_j)(t) without clipping, the diagonal lower remains by the same one-sided estimate. That second observable lies in L³ and its centered spectral measure is absolutely continuous (L² closure of the individual centered quadratic subspaces, as in [PhysicalBandLongMemory.md](PhysicalBandLongMemory.md)). In this variant the fixed covariance tends to zero and still belongs to no finite Lᵖ.

## A pointwise negative three-point correlation

There is a complementary selection with a sign at every sufficiently large pair of lags. Here the observables are L³ and need no Baire choice. Split every origin annulus into three pieces of equal mass and let f_(cj) be the three normalized indicators. Let w_j=2^(−j), j≥1, and define Y_c(t)=Σ_j w_j S_(f_cj)(t). These are nonnegative L³ random variables of mean one. For distinct c,d all covariances Cov(Y_c(t),Y_d(s)) equal zero by disjoint supports and Wick fourth. Each mixed three-intensity product with one of each color has expectation at most one for every shift, and its deficit dominates the product of the three principal squared profiles integrated over ξ. In particular a single same-scale term j,j,j gives a deficit ≥δ'>0 for |t|,|s|≤T_j=1/(100r_j), as above. By positivity and convergence of the three series in L³, 

    −E[(Y₁(0)−1)(Y₂(t)−1)(Y₃(s)−1)] ≥ δ' w_j³    whenever max(|t|,|s|)≤T_j.

Given any positive rate tending to zero, replace it by its decreasing tail supremum. Choose r_j recursively so the annuli remain disjoint and η(T_j)≤δ' w_(j+1)³. On every range T_(j−1)≤max(|t|,|s|)≤T_j the connected three-point deficit is then ≥η(max(|t|,|s|)). Thus these three fixed disjoint marked channels have identically zero cross-covariances and arbitrarily slow higher-order dependence even pointwise. The standard cubic moment bound ensures that all products used in this claim are integrable.

For a comparison using single rank tests rather than sums of quadratic observations, split a full geometric sequence of annuli [c₀r,r] into three equal-mass colors. Every color accumulates mass ≍u^(1/3) in [0,u], by the contribution from a complete annulus immediately below u. Take one weight x^(−1/6)/(8+log(r₀/x)) on (0,r₀] times each color indicator. Each is in L² and has low-frequency squared Fourier integral ≳T^(2/3)/log²T by the positive Fejér estimate in [PhysicalBandLongMemory.md](PhysicalBandLongMemory.md). The connected three-intensity deficit at lags t,s dominates ∫|A_f(ξ)|²|A_g(ξ+t)|²|A_h(ξ+s)|²dξ. Its integral on [−T,T]² is ≳T²/log⁶T, by restricting |ξ|≤T/2 and using the three low-frequency estimates. This single-weight connected correlation belongs to no Lᵖ(R²) for finite p≥1 by Hölder.

These are conditions on deterministic modulation of the limiting field of a hypothetical cubic row. They place no prohibition on a general field with sufficiently slow nonlinear dependence and do not decide unrestricted Erdős 41.

