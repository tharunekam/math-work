# Smooth level sets for synchronized rank paths of any integer Sidon array

The typical-rank atomlessness theorem in `AlmostEveryRankFourierIntensity.md` extends to arbitrary Sidon (B₂) rows. There is no six-moment assumption. More generally fix pairwise different positive multipliers λ₁,…,λ_d and consider V(t)=(Z(λ₁t),…,Z(λ_dt)), for time t in a compact interval away from zero with λ_jt≤1. For any fixed real C² observable f(t,z) with bounded spatial gradient, bounded Hessian, and bounded first time derivative (and continuous gradient in time uniformly on the tested region), its scalar law gives zero mass from regular points to every level for almost every t:

    P(f(t,V(t))=y, |∇_z f(t,V(t))|>0)=0 for all real y, for a.e. t.

The exceptional times may depend on f and on the path law. This includes any countable list of observables simultaneously. Spatially local statements follow by smooth cutoffs and exhaustion by smaller compact neighborhoods. In particular the intensity of a single Sidon Fourier prefix has an atomless limiting angle law at almost every rank time, with arbitrary center anti-concentration uniformly on each moving proportional rank interval as formulated in the previous note. The real and imaginary amplitudes can both be included by identifying C^d with R^(2d).

## Estimates preserved at order two

For uniform θ and an independent uniform unit scalar U, take n⁻¹ᐟ² UΣ e(a_iθ) and interpolate in rank. A Sidon row gives exact orthogonality for disjoint complex increments and E|X|⁴≤2δ² for blocks of normalized length δ. This yields path tightness and preserves second moments in weak limits. Fourth moments need only satisfy the following upper inequalities. If X_ij is the increment over [λ_j t_(i−1),λ_j t_i], with d_ij=λ_j(t_i−t_(i−1)), and the total time window is sufficiently short, all these intervals are disjoint across i,j. Put W_ij=X_ij/√d_ij. For each fixed j,

    || K⁻¹ Σ_i (|W_ij|²−1) ||₂ ≤ K⁻¹ᐟ²,
    || K⁻¹ Σ_i W_ij² ||₂ ≤ √(2/K).

For j≠k both K⁻¹Σ_i W_ij W_ik and K⁻¹Σ_i W_ij conjugate(W_ik) have L² norm at most K⁻¹ᐟ². In the finite row, expand the squared moduli and apply the two possible pairings of equal pair sums. Disjoint supports remove all cross terms; in a single block, the finite fourth correction subtracts repeated sites. These bounds survive weak limits by lower semicontinuity of the nonnegative polynomial expressions. This avoids presuming uniform integrability of the fourth moment of Sidon rows. All W_ij are also exactly orthonormal in complex L², by second moments. The independent phase enforces circular orientation without changing intensities.

## Conditional local quadratic variation and Bessel's bound

Suppose a positive-measure set of times has a level y_t with mass at least β on points with |∇_z f|≥c>0. Fix ε>0 smaller than β/2. As in the interval selection in `AlmostEveryRankFourierIntensity.md`, find a positive-measure subset of times with y_t in a common inner interval J, contained strictly inside a larger finite interval I, and P(f(t,V(t))∈I outside its selected atom)≤ε. The marked mass restriction is measurable by restricting first to a closed gradient threshold and compact z. A countable exhaustion permits fixed β,c and compact region. There is at most one such β-sized atom in I.

Take K+1 times from that subset in a window of width w as small as desired. On the starting event A where f(t₀,V(t₀))=y₀ and the gradient has magnitude ≥c, P(A)≥β. With probability at most ε+o_w(1) on A, each later observable misses its selected atom. The travel from J to outside I is controlled by its L² continuity and their positive separation. Define G_i=∑_j√λ_j ∇_j f(t₀,V(t₀))·W_ij, the real Euclidean scalar product in each complex coordinate. Taylor's theorem and the increment fourth bounds give

    || [f(t_i,V(t_i))−f(t_(i−1),V(t_(i−1)))]/√(t_i−t_(i−1)) − G_i ||₂ = o_w(1).

Indeed the quadratic Taylor remainder is O((t_i−t_(i−1))¹ᐟ²) after division. Freezing the preceding gradient costs O(√w) by its spatial Lipschitz bound, fourth moments and Hölder. For the bounded-gradient time variation the cost tends to zero on compacts, with the tails controlled by the fourth moments and bounded derivatives; assuming a bounded mixed derivative yields O(w) there directly. The time change in f itself contributes O(√w). These estimates are uniform over the individual time spacings and K with the fixed simultaneous multipliers.

The L⁴ norms of G_i are uniformly bounded by the fourth moment estimate. On the transferred atom events the displayed normalized f increment equals one deterministic number c_i. Its L⁴ norm is also bounded using the Lipschitz and time derivative bounds; the good event has probability ≥β/2, so |c_i| is bounded in terms of f, λ and β. Hence the restricted squared error E[1_A(G_i−c_i)²] is o_w(1)+O_(f,λ,β)(√ε). Bessel applied to the raw orthonormal W_ij and the fixed gradient variables 1_A∇_j f(t₀,V(t₀)) implies Σ_i |E[1_A G_i]|²/P(A)=O_(f,λ,β)(1). Cauchy–Schwarz handles the finite sum over j. It follows that the averaged E[1_A G_i²] is bounded by O(1/K)+o_w(1)+O(√ε).

On the other hand, expand the squares of G_i. The preceding mean-square estimates on W products show that this same average equals

    (1/2) Σ_j λ_j E[1_A |∇_j f(t₀,V(t₀))|²] + O_(f,λ)(K⁻¹ᐟ²).

All error multipliers are bounded starting gradient functions. The leading term is at least (min λ_j)c²β/2. Taking ε small, K large, then w small contradicts this positive lower bound.

At positive intensity use f(t,z)=h(|z|²/t) on a single coordinate, with h(y)=y/(1+y), which has nonvanishing spatial gradient at every nonzero z. An atom at zero complex amplitude is excluded using f(t,z)=Re z, with constant nonzero gradient. This proves full single-rank intensity atomlessness for Sidon arrays as well. For the finite uniform consequence take angular concentration functions with shrinking tolerance, pass to a continuous array path limit, and use convergence in law at almost every t and bounded convergence. No positive Hölder exponent for the limiting distributions is asserted.

The finite pair-sum cancellation entering the fourth moments is checked by `FourierBlockPairing.pairings` and `.disjoint_blocks` in the B₃ interface. The direct Sidon hypothesis supplies exactly the same two possible pairings. The analytic statements here use ordinary probability and limit arguments.

