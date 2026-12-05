# Exactly which shared-shift optima survive a cubic diameter cap

With equal color sizes m, let B(t), D and τ=|t|/D be as in MacroscopicSharedEnvelope.md. On every open staircase interval

    1+1/(h+1) < τ₀ < 1+1/h,    h≥1,

there exist integer B₃ examples with m→∞, |t|/D→τ₀, t outside A−A, liminf m³/D>0, and B(t)/m²→3h/(3h+1). Together with CriticalSharedShiftDeficit.md, this characterizes all positive target ratios ≤2 at which a cubic-size family can approach the unconstrained limiting optimum. Saturation is possible in every open staircase interval; the deficit forbids it on 0<τ₀≤1 and at all staircase endpoints. For h=1, CriticalFirstStepExtremizers.md gives the stronger exact equality B(t)=3m²/4 at finite m without adding endpoint vertices.

There is also a sharp order of decay in the allowed cubic density near every upper endpoint. Set F=3h/(3h+1) and τᵤ=1+1/h. Among sequences saturating this step at a fixed τ₀, the supremum of limsup(m³/D) lies between cₕ(τᵤ−τ₀) and Cₕ(τᵤ−τ₀), with cₕ>0 independent of τ₀ and Cₕ=12h(3h+1)³/(h+1)⁴. The argument is given below.

The proof uses an absolutely irreducible algebraic curve of degree bounded in h and the Lang–Weil estimate. None of its estimates gives an infinite root counterexample.

## A fixed vector shift on the cubic moment curve

Work over Fₚ for primes p>max(3,h). Write M(x)=(x,x²,x³), and v=(1,−1,−2). For a core input z, take u=−1+1/(z+1). For a core output y satisfying

    y+1/y=z+1/(z+1),

take w=1/y. Then

    M(y)+M(w)−M(z)−M(u)=v.

Indeed the positive pair has sum S=z+1/(z+1) and product 1. The negative pair has sum S−1 and product 1−S, as z(−1+1/(z+1))=1−S. Substituting these into the power-sum identities for two roots gives differences (1,−1,−2). All formulas concern nonvanishing denominators.

Starting at z₀, choose zⱼ as the output y of the preceding zⱼ₋₁. The j-th record has core input/output zⱼ₋₁,zⱼ and auxiliary input/output −1+1/(zⱼ₋₁+1),1/zⱼ. A length-h spine uses 3h+1 distinct field parameters when all these core and auxiliary parameters are distinct.

## A bounded-degree absolutely irreducible curve over each large prime field

The h equations on z₀,…,zₕ are scalar cubics

    (zⱼ₋₁+1)zⱼ² − [zⱼ₋₁(zⱼ₋₁+1)+1]zⱼ + (zⱼ₋₁+1)=0.

For every fixed predecessor this is a nonzero polynomial of degree at most two in the successor, including predecessor −1, when the polynomial is −zⱼ. Thus the projection to z₀ has finite fibers of size at most 2ʰ, and the common zero set has dimension at most one.

Put z₀=T in Fₚ((1/T)). Whenever z=T+O(T⁻²), set s=1/z and solve for R=y/z in Fₚ[[s]] using

    R² − [1+s²/(1+s)]R + s² = 0,     R ≡ 1 mod s.

The root lifts uniquely by the formal Hensel lemma because its derivative modulo s is one. Expanding through s³ gives R=1−s³+O(s⁴). Thus y=z−z⁻²+O(z⁻³), and iterating gives zⱼ=T−jT⁻²+O(T⁻³). The core values are pairwise distinct for p>h. The positive auxiliary values 1/zⱼ have leading term T⁻¹ and are distinct by injectivity. The negative auxiliaries −1+1/(zⱼ₋₁+1) have leading constant −1 and are likewise distinct. The three classes are disjoint and the rational denominators are nonzero.

The kernel of evaluating the polynomial coordinate ring at this Laurent tuple defines an irreducible curve C over Fₚ: z₀ is transcendental and all successors are algebraic over Fₚ(z₀). The curve remains irreducible after adjoining F̄ₚ. Indeed, in any finite extension of constants, choose a basis over Fₚ. A constant-linear combination of series in Fₚ((1/T)) vanishes precisely when the series coefficients of every basis element vanish. Hence after scalar extension the coordinate ring still embeds into a Laurent series field and is a domain. The curve is a full dimension-one irreducible component of the cubic equations, of degree at most 3ʰ by Bézout.

Remove the points where a denominator vanishes or two of the 3h+1 parameters coincide. These conditions are a bounded list of polynomial equations of bounded degree after clearing denominators. None contains C, as its generic Laurent tuple avoids them. Bézout bounds the number of deleted geometric points by a constant depending only on h. The uniform Lang–Weil estimate for absolutely irreducible affine curves of bounded degree now gives p+Oₕ(√p) valid rational points on C. In particular there are ≫ₕp valid ordered spines for all sufficiently large p. A reference for the uniform affine estimate is Cafure and Matera, *Finite Fields and Their Applications* 12 (2006), Theorem 7.1. [Article](https://doi.org/10.1016/j.ffa.2005.03.003) [Preprint](https://arxiv.org/abs/math/0405302)

Any field element occurs in only Oₕ(1) of these spines. Specifying a core parameter leaves at most two choices at each other step, both forwards and backwards: the displayed cubic is of degree at most two in either variable and is nonzero in the predecessor for every fixed nonzero successor. Specifying an auxiliary determines its associated core by an invertible rational formula. There are only 3h+1 roles. Thus a greedy selection gives ≫ₕp mutually vertex-disjoint spines. Retain 3M of them, where M≥cₕp for a constant cₕ>0 and all sufficiently large primes.

## Lifting the spines to genuine integer B₃

Assign the spines in equal numbers to the ordered core–auxiliary color pairs (1,2),(2,3),(3,1). Let r(x) be the representative of M(x) with coordinates in [0,p−1]. For each core vertex and each negative auxiliary use vector r(x). For the positive auxiliary of a gate (z,u,y,w) use instead the integral vector

    v + r(z)+r(u)−r(y).

It reduces to M(w) modulo p. Each positive auxiliary occurs in one gate only, so these choices are consistent. Every intended gate now has exactly the same vector difference v over the integers. Add (2p,2p,2p) to every vertex and encode the three coordinates in base 16p+16. Digits are nonnegative and below 4p+2, so equality of two three-term sums implies coordinatewise equality and therefore equality of the three power sums modulo p. Newton's identities give equality of the field parameter multisets, as all parameters are distinct and p>3. This proves B₃ over the integers. The resulting span is O(p³) and the common encoded signed shift t₀ is the base encoding of v (it may be negative).

## Attaining an arbitrary ratio in the open step

Fix a rational σ=a/b strictly between τ₀ and 1+1/h. Take an integer K=Cp³, where the positive constant C is sufficiently large for this fixed choice and τ₀. Within a spine add j(a−b)K to the j-th core vertex (0≤j≤h), add zero to every negative auxiliary, and add bK to every positive auxiliary. The displacement is t₁=t₀+aK for every gate. These lifts preserve B₃, since K exceeds three times the low-part diameter, so reducing any triple equality modulo K gives an equality of low sums. The maximum high digit is b because h(a−b)<b; each color contains auxiliary vertices at both 0 and bK. Each color diameter, and the span of the union, is bK+O(p³). Choosing C large ensures that t₁ is positive, that it exceeds the span of the whole union, and that t₁ divided by the maximal color diameter lies above τ₀ and below the upper endpoint of the same step. All three colors currently have m₀=(3h+1)M points. The 3hM exhibited records exhaust their forest bound, so there are precisely 3hM records.

Multiply the points and t₁ by 64. For each of the three colors add just one integer, in residue class 1, 4, or 13 respectively modulo 64. Choose the integer so that the new color diameter differs from 64t₁/τ₀ by at most 64. This extends each color for large p by the strict margin obtained above. The residues {0,1,4,13} have distinct unordered triple sums modulo 64: sums using a fixed number of 13s lie in disjoint intervals as that number changes, and the remaining digits 0,1,4 have unique triple sums. The greatest residue sum is 39. Thus an equal triple sum of augmented points has the same multiplicity of each added singleton on both sides. Cancelling them leaves an equality among the old points, where uniqueness of shorter sums follows by padding. Therefore the augmented set is B₃.

The new displacement t=64t₁ is outside A−A: differences of different singleton residues or a singleton and an old point are nonzero modulo 64, and the old span is below t. A new pair record at t involving a singleton would have equal unordered residue pairs by B₂ of the residue set, and would cancel the same singleton from both sides, forcing t to be a single difference. Hence all pair records remain precisely the old 3hM. At m=m₀+1 their shared-triple lifts give B(t)=3hMm. We have B(t)/m²→3h/(3h+1), t/D→τ₀ and D=Oₕ,τ₀(p³) while m≫ₕp. This establishes cubic-size saturation on every open step.

## Linear density loss near a staircase endpoint

Let x=B(t)/m², η=m³/D and τ=t/D. The implicit inequality in CriticalSharedShiftDeficit.md gives

    η ≤ 324[(3−2x)(1+1/(12D))−xτ]/(3−2x)⁴.

Along a sequence with x→F and τ→τ₀ in the open step, D→∞ and 3−2F=Fτᵤ. Therefore

    limsup η ≤ [324F/(3−2F)⁴](τᵤ−τ₀)
             = [12h(3h+1)³/(h+1)⁴](τᵤ−τ₀).

For the matching lower bound let δ=τᵤ−τ₀. The field curves and the disjoint-spine selection above depend only on h, hence M≥c′ₕp uniformly in τ₀. Use the high template a=h+1, b=h: the j-th core receives jK, and the two auxiliaries receive zero and hK. The low span and |t₀| are bounded by Aₕp³. Choose K=ceil(Bₕp³/δ) with a sufficiently large constant Bₕ depending only on h. The high gate displacement is t₁=(h+1)K+t₀ and each original color span is at most hK+Aₕp³, so

    t₁−τ₀(hK+Aₕp³) ≥ hδK−3Aₕp³ > 0.

Also t₁ exceeds the full unaugmented span and K exceeds three times the low span. Before endpoint extension the measured ratio is above τ₀; it cannot exceed τᵤ, since the known connected component of at least h gate nodes forces h(t₁−D)≤D. In particular the original staircase step is h, and the 3hM exhibited records exhaust the bound for the 3(3h+1)M available vertices. Add the three singleton endpoints exactly as above. Now m=(3h+1)M+1 and D≤C′ₕp³/δ for a constant independent of τ₀. Consequently liminf(m³/D)≥cₕδ while x→F. These upper and lower estimates concern the same class of saturating sequences.

The companion verify_critical_staircase_spines.mjs constructs the field configurations directly and checks ordinary integer B₃ after both lifts and endpoint additions. Its h=6 run over F₄₀₀₁ finds 3,992 valid ordered spines and a greedy family of 56 disjoint ones. The retained finite example has 39 points per color, all 273,819 unordered triples are distinct, and it has exactly 1,404 shared translates.
