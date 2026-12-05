# All-modulus upper bounds for the original modes and diameter

For Gₙ=SL₂(ℤ/n) with the original signed S,T marking, let mₙ be any global maximizing sphere radius, qₙ its median radius under the uniform distribution, and Dₙ its diameter. As n→∞ through **all** integers,

    max(mₙ,qₙ) ≤ (24.735+o(1))log n,
    Dₙ ≤ (49.47+o(1))log n.

In fact the ball at radius (24.735+o(1))log n misses o(|Gₙ|/log n) elements. These explicit constants use the earlier integral good-word count. The sharper prime-level result remains available. This argument uses no spectral-gap constant or expansion assumption about an arbitrary composite level.

## Integral probability and its reductions

Let φ=(1+√5)/2, c=5.335, σ=2.567, η=.433. At integral radius r retain the good positive-normal-form words whose sufficiently long prefixes satisfy the earlier norm bound, and put uniform probability μᵣ on one integral signed spelling for each retained projective endpoint. These sets depend only on r and the fixed good-prefix tolerance. Their cardinality is ≍φʳ; they have word support in the original signed ball of radius r. The collision bound of 59de2f44ca3c76f0bc1eb1c77922797126afeaf0, *before* restricting to its injective-growth range, yields

    |G_d| ‖μᵣ mod d‖₂²
      ≤ C d³ φ^{−r} + Cε exp((4μ−2log φ+O(ε))r).                 (1)

Here the norm is the counting-measure ℓ² norm and μ≤.260820635 is the certified per-letter Lyapunov exponent. Indeed the diagonal contributes the reciprocal of the set size; the number of ordered nondiagonal good-word collisions is Oε(d^{-3} exp((4μ+O(ε))r)). A signed collision implies a projective collision. The underlying divisor and thin-triangle estimate applies uniformly for r≤C₀log d with any fixed C₀ and sufficiently large d; that hypothesis excludes nontrivial parabolic kernel elements in the radius-2r search. Strict adjacent growth had required showing the collision term small, which is unnecessary here.

For N>1 take r=⌊c log N⌋. If s=log N/log d belongs to any fixed compact subinterval of (0,∞), (1) gives

    |G_d| ‖μᵣ mod d‖₂² ≪ d^{g(s)},      g(s)=max(3−σs,ηs).

This uses c log φ>2.567 and c(4·.260820635−2log φ)<.43139. Fix the good-prefix tolerance small enough for the second exponent to remain <.433. Define f(s)=max(0,1−g(s))=max(0,min(σs−2,1−ηs)). Only 2/σ<s<1/η is useful. All estimates below apply (1) within that single compact range.

## Dimension of a representation of exact conductor

For a complex irreducible representation of SL₂(ℤ/pᵉ), let pᵃ be its least modulus of factorization, a≥1 for a nontrivial representation. Its upper-unipotent restriction contains a character of additive order pᵃ. Otherwise U(p^{a−1}) acts trivially and the representation factors through level p^{a−1}. To justify the latter assertion when a≥2, work in the local ring: the normal closure of all U(p^{a−1}z) also contains the corresponding lower unipotents. If u≡1 mod p^{a−1}, the Weyl product w(u)=U(u)L(−u⁻¹)U(u) agrees in the quotient with w(1), giving diag(u,u⁻¹)=w(u)w(1)⁻¹ in that same normal subgroup. Every matrix in the reduction kernel has upper-left entry a unit congruent to 1, and Gaussian factorization into lower unipotent, diagonal, upper unipotent puts it in the normal closure. When a=1 the normal closure of U(1) contains both elementary subgroups and generates the whole group by the same Gaussian elimination (swap rows first if needed).

Diagonal conjugation by diag(u,u⁻¹) transports an occurring primitive character to its square-unit orbit. Its size is at least φ_euler(pᵃ)/4: the kernel of squaring on local units has size at most four. For odd p this follows by factoring u²−1; for p=2 the consecutive even neighbors u±1 have gcd two, yielding at most four solutions. Thus the representation dimension is ≥pᵃ/8. By CRT, irreducibles at level n are tensor products of local irreducibles, and their exact conductor d|n is the product of the local conductors. Hence every primitive-at-d irreducible has dimension at least d/8^{ω(d)}=d^{1−o(1)}. The last estimate is elementary since a product of k distinct primes is ≥(k+1)!. This includes all representations sensitive to the signed center.

## Using a packet at its own conductor

For finite G use the unnormalized Fourier transform of a probability on G. Each transform at a unitary irreducible is a contraction and Plancherel gives

    Σ_ρ dim(ρ) ‖μ̂(ρ)‖²_HS = |G|‖μ‖₂².

View representations of exact conductor d|n on G_d. At an active scale s the squared operator norm is at most d^{−f(s)+o(1)} by (1) and the dimension bound. On the remaining scales use only contraction. For an ordered product of packets, select any one active packet j for its Hilbert–Schmidt norm and bound all other active packets with their operator norms on both sides. Summing over all exact-conductor-d irreducibles gives

    Σ_{cond(ρ)=d} dim(ρ) ‖ν̂(ρ)‖²_HS ≤ d^{1−Σ_i f(s_i)+o(1)}.   (2)

The selected packet contributes d^{g(s_j)}=d^{1−f(s_j)} because the entire Plancherel sum at its own level d is available. Arbitrary additional probability measures anywhere in the product preserve this upper bound. Only boundedly many active packets are used at each conductor, uniformly in n, so there is no accumulated o(1) from the many inactive scales.

## One schedule for every divisor simultaneously

Set θ=29/40. For a real top level X use two packets at N=X and one at every subsequent N=X^{θ^j} for j≥1, stopping when ⌊c log N⌋=0. The total support cost is at most

    c (2+θ/(1−θ)) log X = 24.735 log X.

For any 1<d≤X choose j≥0 and θ≤u≤1 such that log d=θ^j u log X. Then s_i=θ^{i−j}/u. Only i−j in {−2,−1,0,1} can be useful. For j=0,1,2 and j≥3 the four possible weighted sums of f have minima respectively

    79606/74443, 2700781/2158847, 27949243/27712000, 63081049/62606563.

Each exceeds 1.007. To verify, use z=1/u in [1,40/29]. Every summand is piecewise linear in z with breakpoints at (2/σ)/θ^k, 1/θ^k and (1/η)/θ^k. Evaluate the endpoints and included breakpoints; j≥3 uses the same four unweighted terms. The complete rational certificate and its numerical outputs are 8c8fd00d1f8a8df338b9f3f2478b4aa95e6c1094 and 5682547b1f947a88e5585cb2b1bb4991ebbb08a7. Lean 4.33.1 independently proves all four inequalities uniformly over every rational z in the interval, not just the sampled breakpoints (source 8e75a04ae12d1750da6dd4ea617e32538fc4451b). Continuity extends these to every real z. All active radii are nonzero for sufficiently large d. By (2) this schedule contributes O(d^{−.006}) to the primitive squared Fourier sum, uniformly for large d. Four copies improve the bound to O(d^{−3}).

## Summing the conductor contributions

Let Y=exp(log n/√(log log n)), take the schedule at X=n, and append four schedules at X=Y. For d|n with d≥Y the sum of the large-conductor squared Fourier contributions tends to zero faster than every fixed negative power of log n. Indeed the number of divisors is exp(O(log n/log log n)). Split the prime factors at √(log n): small primes allow at most (1+log₂ n)^{√(log n)} choices, and for large primes the total exponent is ≤2log n/log log n, which bounds their number of divisor choices by 2^{2log n/log log n}. For M≤d<Y even the sum over all integers d is O(M^{−2}) by the four extra schedules.

Finally append a probability on signed words projecting uniformly onto G_L, L=lcm(1,…,⌈M⌉). Choose one generating word for each element of G_L and give each equal weight. The elementary generators reduce surjectively, by CRT and elementary elimination in each local ring, so every nontrivial conductor d<M is killed exactly. For fixed M this costs a fixed number of steps. Plancherel applied on Gₙ now bounds the missing fraction of the resulting ball by O(M^{−2})+o(1): each missing element contributes its entire squared uniform mass to ‖ν−uniform‖₂². Choose M fixed and large to obtain more than half of Gₙ. Two translates of this symmetric ball intersect, proving Dₙ≤(49.47+o(1))log n, simultaneously for every sequence of moduli.

To locate *all* global modes, now allow M=(log n)^{3/4}. The just-proved diameter bound at L gives a uniform section supported in O(log L)=O(M log M)=o(log n) signed steps. The extra schedules at X=Y also cost o(log n). Thus the missed fraction is O((log n)^{-3/2}) plus a smaller term. A largest sphere has size at least |Gₙ|/(Dₙ+1)≫|Gₙ|/log n. No later sphere can be a global maximizer. The same ball already contains more than half the group, proving the median assertion. Increasing the number of repetitions at Y similarly yields a missed fraction O((log n)^{-A}) for any prescribed fixed A without changing the leading radius.

The order O(log n) for arbitrary congruence moduli is known in the literature, for example Lam Pham and Xin Zhang, *Logarithmic bounds for the diameters of some Cayley graphs*, arXiv:1910.05718. The statements here concern explicit coefficients, word-distribution tails, and every maximizing sphere in this particular signed marking. They do not decide the remaining short-scale monotonicity comparisons.
