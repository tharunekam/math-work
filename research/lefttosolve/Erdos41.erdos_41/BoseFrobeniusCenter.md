# One common center for all infinite logarithmic rays

Let F⊆E have characteristic p>0, let t∈E have infinite multiplicative order, and let L be an affine F-line in E that avoids zero. Suppose S={n≥0 : tⁿ∈L} is infinite. There is a rational number c, a single power Q>1 of p, and a finite nonempty list of positive rational numbers dⱼ such that S differs only finitely from the **disjoint** union of

    {c+dⱼ Qᵏ : k≥0}.

Consequently |S∩[0,X]|=m log(X)/log(Q)+O(1) for an integer m≥1. All rays have the same center. If c is fixed, every n∈S with n>c generates an infinite ray lying entirely in S.

For cubic Bose clouds, [SingleFrobeniusOrbit.md](SingleFrobeniusOrbit.md) already proves the stronger single-prime-to-p orbit containment by a function-field descent. The argument below obtains a common center directly from semilinearity over any ambient field. Its input is the [classification by recurrence zeros](BoseLineCompactness.md), which also gives the characteristic-zero and finite-cutoff statements. The common center follows from the field geometry.

For e≥0 write Lₑ for the affine F-span of {z^(pᵉ) : z∈L}. It is a line, and taking this operation for e followed by f gives L_(e+f). Indeed if L=A+B F then Lₑ=A^(pᵉ)+B^(pᵉ) F, as the images of the parameters 0 and 1 determine its span, even when F is imperfect.

The multiplicative stabilizer of L is trivial. If vL=L, comparing directions gives v∈F×. Writing L=B(θ+F), θ∉F, the translated base points then require (v−1)θ∈F and hence v=1. Thus for each e there is at most one integer bₑ with t^(bₑ)Lₑ=L.

Every infinite order-one ray in the earlier classification has exponents nₖ=c₀+c₁p^(ek) for all sufficiently large k. Put b=(1−pᵉ)c₀, an integer because two consecutive nₖ are integers. The map z↦tᵇ z^(pᵉ) sends two distinct consecutive points of the ray to two distinct points of L. Their affine span is L, so tᵇLₑ=L. This argument also gives a three-point local recognition rule: if n, qn+b and q²n+(q+1)b are distinct nonnegative exponents in S, where q=pᵉ, then the same map preserves L and every subsequent nonnegative iterate of every exponent in S stays on L.

Let J be the nonnegative e for which bₑ exists. It contains 0 and at least one positive element. Composition shows closure under addition with b_(e+f)=b_f+pᶠ bₑ. It is also closed under positive differences: for e≥f in J, raising the equality t^(b_f)L_f=L to the p^(e−f) map and taking affine spans gives t^(p^(e−f)b_f)Lₑ=L_(e−f). Hence t^(bₑ−p^(e−f)b_f)L_(e−f)=L. It follows from the Euclidean algorithm that J=gℕ for its least positive element g. Set Q₀=pᵍ and c=b_g/(1−Q₀). Then b_(kg)=(1−Q₀ᵏ)c. In particular every earlier infinite ray has center c, and the primitive affine map n↦Q₀n+b_g preserves S whenever its output is nonnegative.

The finite classification initially allows different powers Q₀ᵏ. Take any common multiple of their exponents to obtain a single Q by splitting each ray into finitely many residue classes. Two rays with common center and common Q that meet are identical after shifting their starting indices. Merging such tails gives the stated disjoint list and precise count. The primitive map yields the last statement with ratio Q₀. For Q itself the same conclusion follows by iteration.

## A recurrence formulation for the unmodeled integer problem

There is a corresponding obstruction that does not require an affine-line representation. Let H(i) satisfy liminf log(2+H(i))/i=0 and fix a positive integer d. There is a finite K=K(H,d) such that no Sidon row a₁<⋯<a_K≤H(K), with aᵢ≤H(i) throughout, is the exact set of zeros up to a_K of a scalar linear recurrence of order at most d over **any** field. The recurrence, its coefficients, its initial values and its characteristic can depend on the row. Equivalently, finite Sidon prefixes below such deadlines have unbounded minimum order of a recurring field-valued sequence that vanishes exactly at their chosen positions.

Otherwise pass to a common infinite bounded-prefix row and the ultraproduct of the recurrence fields. Pad shorter recurrence relations to the same monic order d by multiplying the annihilator by a power of the shift. The coefficients and first d values yield an actual scalar recurrence in the ultraproduct. At any fixed integer n, the long prefixes eventually extend beyond n and their membership pattern there stabilizes, so its zero set is exactly the infinite Sidon row. The Skolem–Mahler–Lech and Derksen zero-set argument in the companion note classifies each such infinite Sidon zero set as a finite union of positive-characteristic geometric rays, contradicting the deadlines. The common-center strengthening above uses the line geometry and does not follow from this general recurrence argument.
