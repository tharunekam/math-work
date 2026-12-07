# Total-variation compactness of the bulk Fourier intensity at a single rank

Fix h≥2 and D<∞. For every n-site integer B_h set A of diameter at most Dn^h, form X_A(θ)=n⁻¹ᐟ²Σ_(a∈A)e(aθ), with uniform θ on the circle and e(x)=exp(2πix). For n→∞ the probability laws of |X_A|² are relatively compact in **total variation**, and every limit has a Lebesgue density. In particular for every ε>0 there are η>0 and n₀, depending only on h,D,ε, such that any Lebesgue measurable E⊂R of measure ≤η has P(|X_A|²∈E)<ε for every such n≥n₀ and A. The sets E can vary arbitrarily with the row. The theorem applies to every individual full rank and to every subrow satisfying its own diameter condition. Its proof uses physical frequency shifts at the inverse diameter scale.

There is a weighted statement with a weaker combinatorial hypothesis. Take any finite Sidon arrays of distinct integer frequencies a_i with arbitrary complex deterministic weights w_i normalized by Σ|w_i|²=1. Translate and rescale physical positions to x_i=(a_i−c_n)/L_n in a fixed compact interval [0,D], with L_n>0. Suppose μ_n=Σ|w_i|²δ_(x_i) converges weakly to a nonatomic probability μ. Then every sequence of the angle laws of |Σw_i e(a_iθ)|² has a total-variation convergent subsequence with an absolutely continuous limit. Even when the weights and arrays vary, only the weighted physical profile is material to this statement.

## The stationary analytic process of physical frequency shifts

After translating the integer support by its minimum, which changes only a common unit phase, take c_n=0. More generally the factor e(−c_n η/L_n) is a harmless deterministic unit phase for the intensities and lag averages below. Consider the random entire functions

    X_n(z)=Σ_i w_i e(a_iθ) e(z x_i).

Their intensity processes on the real axis are stationary in z, since replacing θ by θ+t/L_n preserves uniform measure. With a nonzero c_n the process itself may acquire a common drift phase under time shifts, which leaves all intensity pushforwards unchanged. Each analytic coefficient before division by k! has L² norm at most (2πD)^k by ordinary orthogonality. For every compact disk the expected supremum is bounded by the exponential Taylor majorant, uniformly in n. Markov's inequality on a countable sequence of disks and Montel's theorem give tightness for uniform convergence on compact disks. Extract a weak analytic limit X. Its intensity is stationary. It has almost surely finite exponential type: its Taylor derivatives have squared expectation at most (2πD)^(2k) by lower semicontinuity. Borel–Cantelli therefore bounds |X^(k)(0)|≤C(ω)(1+k)²(2πD)^k for all k, giving |X(z)|≤C′(ω)(1+|z|)²exp(2πD|z|).

## Lag averages exclude constant modulus, including random radii

For real v, set A_R(v)=R⁻¹∫₀ᴿ X(η+v) conjugate(X(η)) dη. At finite n the expectation is μ̂_n(−v), using the Fourier convention with negative sign. Its centered squared L² norm is exactly

    Σ_(i≠j) |w_i|²|w_j|² |R⁻¹∫₀ᴿ e(η(x_i−x_j))dη|².

To see this, expand the centered product in the angular characters e((a_i−a_j)θ); each nonzero directed gap occurs once by Sidon uniqueness. The unit phase e(v x_i) has no effect on the coefficient norm. This calculation avoids any moment-convergence assumption beyond the displayed finite identity. Bound the sum by the full μ_n⊗μ_n integral, including its diagonal. The fixed-R kernel is bounded continuous and μ_n converges weakly with compact support. Analytic path convergence, followed by lower semicontinuity of this squared deviation, yields

    E|A_R(v)−μ̂(−v)|² ≤ ∫∫ |R⁻¹∫₀ᴿ e(η(x−y))dη|² dμ(x)dμ(y) → 0.

The final limit is dominated convergence, since the diagonal has zero μ⊗μ mass.

If |X(η)| were constant on any sample, its constant need not a priori be deterministic. The v=0 convergence forces the constant squared amplitude to equal one almost surely on the event of a constant path modulus: there A_R(0) equals that same random variable at every R. An entire function f of the above growth with constant positive modulus on R must have the form C exp(iαz) with α real. Indeed f(z)conjugate(f(conjugate z))=|C|² identically, so it has an entire logarithm g, and both f and its reciprocal have the stated exponential growth. Thus |Re g(z)|=O_f(1+|z|). The positive Fourier coefficients of Re g on |z|=R give half of g's Taylor coefficients times R^k, so all coefficients of order k≥2 vanish on sending R→∞. The constant real-axis modulus gives the claimed pure character. On such samples |A_R(v)|=1 for every v,R. But every nonzero v satisfies |μ̂(−v)|<1: equality would put the nonatomic μ on a countable level set of the character. The lag convergence therefore rules out this event. We have proved that almost surely g(η)=|X(η)|² is a nonconstant real-analytic function.

## Strong convergence of the intensity densities

For a nonconstant real-analytic g on a neighborhood of [0,1], the pushforward of uniform dη on [0,1] under g is absolutely continuous. More is true. If g_n→g in C¹([0,1]), these pushforwards converge in total variation. Remove arbitrarily short neighborhoods of the finitely many zeros of g′ on [0,1]. On the remaining finite union of compact intervals g is strictly monotone with its derivative bounded away from zero, as is g_n for large n. Inverse-function change of variables gives pointwise convergence of the pushforward densities away from the finitely many image endpoints, and uniform boundedness on a common compact support. The removed mass is arbitrarily small. No derivative bound on the removed parts is needed.

Use a Skorokhod coupling of the convergent analytic processes, so their real-axis squared moduli converge in C¹ on [0,1] almost surely. The preceding deterministic lemma applies almost surely. Taking expectation and using convexity of total variation and bounded convergence gives total-variation convergence of the expected pushforward measures. By stationarity these are exactly the original one-angle intensity law and its limit. The limit is absolutely continuous. This proves the weighted claim. In particular any weakly convergent sequence of such intensity laws also converges in total variation if all its physical profile subsequential limits are nonatomic: otherwise take a subsequence bounded away in variation and apply compactness again.

## Why critical B_h arrays meet the physical hypothesis

For m sites in any integer interval of diameter H the binom(m+h−1,h) unordered h-sums lie in at most hH+1 integer positions. Thus each weak limit of the n⁻¹ site probabilities after scaling by n^h has interval mass at most (h! h |I|)^(1/h). Translation, then taking open enlargements, also handles atoms and intervals whose endpoints vary. The physical laws are tight in [0,D] and all are nonatomic. B_h implies the directed-gap uniqueness used above by padding two-sum equalities. Finally, relative compactness in total variation with absolutely continuous limits gives uniform absolute continuity by a finite-net argument, or by contradicting it along a convergent subsequence. A finite number of initial n≥2 causes no difficulty: there are only finitely many translated rows under the fixed diameter cap and each nonconstant finite intensity is real analytic.

This strengthens the almost-every-rank diffuse-law result for unrestricted Sidon arrays in `SidonSmoothRankLevels.md` by using a physical-profile hypothesis. The analytic total-variation argument is a paper proof. The exact finite covariance input is the unique-gap orthogonality identity, and the corresponding disjoint integer pairings are independently replayed in `FourierBlockPairing.lean`. Neither compactness of the densities nor the presence of non-Gaussian radial feedback by itself contradicts the cubic cap.

