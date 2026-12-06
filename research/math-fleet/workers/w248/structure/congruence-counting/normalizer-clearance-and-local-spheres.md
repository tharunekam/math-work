# A mark with a disjoint translate outside an explicit normalizer neighborhood

Let Γ=PSL₂(ℤ) and Qₙ=SL₂(ℤ/n)/{±I}, with the three projective marks s,t,t⁻¹. Write Bᵣ(g) for the right marked ball gBᵣ(1). Put D₀=diag(1,−1), α=((3+√13)/2)^(1/4), and define the following exact set of modular points:

    Cₙ = {[zI] : z²=1 mod n} ∪ {[zD₀] : z²=−1 mod n}.

For every n,r satisfying **n>2α^(4r+3)+2**, if the right distance of g from Cₙ exceeds 3r+2, at least one of the **two actual left marks s,t** sends the entire ball Bᵣ(g) disjointly from Bᵣ₊₁(g). The same left mark works for every subset of that ball simultaneously. This includes radii r≤(0.83698−ε)log n at every sufficiently large modulus. There is no restriction on the cardinality or connectedness of the selected subset.

Consequently every X⊆Bᵣ(g) has closed bilateral neighborhood of size at least **5|X|/2**. If X belongs to a single projective sphere of radius j≥2, the factor is **11/4**. The basic 5/2 factor transfers to arbitrary signed sets supported in the same projective ball, and 11/4 transfers when both of their multiplicity layers lie in one projective sphere of radius at least two. In particular these conclusions apply to purely paired signed terminal sets. At odd prime powers pᵉ with p≡3 mod 4 the set Cₙ is just the projective identity. Every terminal point is far enough from this set at the above radii for all sufficiently large n. Thus a signed terminal sphere fitting inside one such right ball centered at a terminal point satisfies g_{D−1}≥3g_D/2, or ≥7g_D/4 in the purely paired case. No equidistribution of a terminal sphere is assumed.

At almost every center of a prime level the stronger bounds **9/2** and **19/4** for these two cases hold on the entire right ball through r=⌊2.5949 log p⌋. This is a statement about where the ball is centered; it does not require its points to avoid any particular matrix entries. The global rank problem remains open.

## Short simultaneous conjugates determine the center up to a scalar

If sBᵣ(g) and tBᵣ(g) both meet Bᵣ₊₁(g), then g⁻¹sg and g⁻¹tg have integral marked representatives U,V of length at most 2r+1. Choose their integral signs to match conjugation by a signed representative of g exactly modulo n. Since each integral word of marked length L has operator norm at most α^(L+1), the condition on n upgrades the three modular traces to equalities over ℤ:

    tr(U)=0,   tr(V)=2,   tr(UV)=1.

For the product use an integral word of length ≤4r+2. Also V≠I because its reduction is a conjugate of T modulo n.

These three trace equalities force **simultaneous integral conjugation**, with no unspecified bad primes. Set N=V−I. It is nonzero nilpotent, and tr(UN)=1 implies that the four entries of N have gcd one. Choose a primitive integral generator w of its rational kernel, also its image line. The columns of N are integral multiples of w, say N=wℓ, and ℓw=0. Thus ℓ=m(−w₂,w₁) and |m|=1 by primitivity of N and w. Complete w to an oriented unimodular basis. In that basis V=Tᵐ. Write U'=(a,b;c,−a). The last trace gives mc=1. Conjugating both matrices by Tʲ with j=a/c kills the diagonal of U' and preserves V. The determinant then shows that the resulting U' is mS. For m=1 the pair is (S,T); for m=−1 it is (D₀⁻¹SD₀,D₀⁻¹TD₀). Thus U=M⁻¹SM and V=M⁻¹TM for one M∈GL₂(ℤ).

Modulo n the invertible matrix gM⁻¹ commutes with both S and T **with their actual signed lifts**. Commutation with T makes its lower-left entry zero and its diagonal entries equal. Commutation with S then kills the upper-right entry, over any modulus. Hence g=zM mod n. If M=D₀ᵋh with h∈SL₂(ℤ), then g is the product of a point of Cₙ and the reduction of h.

The right distance to this explicit normalizer set is small. Let d be the free-product syllable length of h in Γ=C₂*C₃ with factors s and st. The length of h⁻¹sh is 2d+1 or 2d−1 according as h's first syllable belongs to the second factor or equals s (with the identity handled directly). Each mark has at most two syllables, so d≤|U|≤2r+1. Conversely h has at most ceil(d/2) non-s syllables, each having marked cost ≤2. Thus |h|≤d+ceil(d/2)≤3r+2. This proves the contrapositive of the stated disjoint-mark theorem.

For odd prime powers pᵉ with p≡3 mod 4, only ±1 have square 1 and no unit has square −1. The signed diameter is at least the projective diameter, which is ≥(3/log 2)log n−O(1) by the cubic ball bound and |Qₙ|≥n³/4. The projection of any true signed terminal point has distance at least the signed diameter minus two. These facts give the asserted terminal clearance from Cₙ.

## A two-step path improves one-sided expansion on every true sphere

Under the size condition the right ball through r+1 lifts injectively: a collision gives a principal word of length ≤2r+2 with every entry of absolute value <n−1. Its matrix must be integrally ±I. The universal profile established in modular-hexagons.cjs gives |N_right[X]|≥3|X|/2. The single disjoint left image contributes another |X|.

For any finite selection in Γ whose points each admit a two-step geodesic to a vertex at distance two from the entire selection, the sharper inequality

    4|N_right[X]| ≥ 7|X|

holds **at every cardinality**. True projective sphere subsets at radius j≥2 always have such a certificate when lifted: descend two steps toward the identity and use the distance-to-origin lower bound against every selected point. On Γ, take the maximum of zero and the truncated radius-two cones from all the witness endpoints, as in all-level-terminal-through-24.md. The selected points have height zero and admit an increasing step. Every height-one point has a height-two neighbor.

The score recurrence in verify-normalizer-ball.cjs uses four labels (neutral zero, selected zero, unselected one, unselected two). In each hexagon-branch state pay 4 for each covered root endpoint and subtract 7 when that endpoint is selected. Only 10,256 allowed local transitions remain in the 256-state system. Starting from the neutral empty branch, exact min-plus iteration reaches a fixed vector on the sixth update. Its empty-exterior entry is zero. By induction on the height this bounds below the score of every finite realization. The constructed cone heights have finite support and so are included. Adding the uniform disjoint left image proves 11/4. The signed bounds use |N[Z]|≥|N_Q[πZ]|+|N_Q[(πZ)₂]|; both multiplicity layers inherit any applicable projected one-sided bound.

## Three disjoint left images at growing prime radii

For prime p, consider the four left translates with marks I,S,T,T⁻¹. Exclude centers where one of the last three images of Bᵣ(g) meets Bᵣ₊₁(g), or two distinct left images meet each other. Any such meeting produces a marked W of length ≤2r+1 conjugate modulo p, up to sign, to one of finitely many fixed nonscalar matrices L (differences of those four marks). A compatible nonscalar pair has O(p) projective intertwiners: it has at most two signed conjugacy equations and the determinant-one centralizer over the field has order O(p). All fixed nonscalars stay nonscalar for sufficiently large p.

Use the certified norm moment Σ_(|W|≤k)‖W‖²¹≪bᵏ, b=31789/50. There are O_ε((1+H/p)H^(1+ε)) determinant-one matrices of norm ≤H with trace in a fixed residue class: count the top-left entry and the factor pairs of the off-diagonal product, treating zero products separately. Balancing with the tail bᵏ/H²¹ as in small-ranks-with-cyclic-folds.md bounds the number of eligible W by p^o(1)[exp(ν₁k)+p^(−21/23)exp(ν₂k)], ν₁=log(b)/22 and ν₂=2log(b)/23. For k=2r+1 this bounds the exceptional fraction by

    p^(−2+o(1)) [exp(2ν₁r)+p^(−21/23)exp(2ν₂r)].

Both exponents are negative uniformly for r≤2.5949 log p, with a positive power saving. The integral right ball remains exact by the all-level systole bound 2 arcosh(p/2)/log α. At all other centers the three left images of X are mutually disjoint and avoid N_right[X]. Adding 3|X| proves the two stronger factors. For a true signed sphere entirely supported in such a ball, the 9/2 bound gives g_{j−1}+g_{j+1}≥7g_j/2. These local comparisons do not establish the location or concentration of the full signed spheres.
