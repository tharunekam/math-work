# Exact subgroup intersections, arithmetic progressions and cubes in the quartic Singer cloud

Use the projective construction and the distinguished line from ShiftFibersAndCubes.md. Write G=F_(q⁴)×/F_q×, H=F_(q²)×/F_q×, m=q+1, g=q²+1, A=ℙ(span{1,θ}), S=A+A. The logarithmic cyclic group G has order mg and H has step g. Write vH for the unique projective subfield line contained in the quadratic polynomial plane. Its split part B=S∩vH has size (m+r)/2, with r∈{0,2} for odd q and r=1 for even q. We identify vH with a copy of H.

## Exact quotient structure and integer lifts

Each of the q² other H-cosets intersects the whole projective polynomial plane in exactly one point. Indeed its vector subspace is a two-dimensional K-line; intersection with the three-dimensional F_q-space U has dimension at least one, and equality follows from uniqueness of the contained K-line. Consequently in G/H all unordered pair sums of the projected vertices have unique representations, except possibly the distinguished center. The q+1 vertices project injectively: a ratio of two different projective linear parameters is a nonconstant Möbius transformation of θ and has degree four, so it cannot lie in K.

The projection of A is centrally symmetric about the sum residue of vH, with reflection x↦center−x. Indeed each projective parameter is a root in a unique member of the base-point-free pencil W; its other root is rational and is its partner in the corresponding split pair. This gives an involution partitioning the q+1 vertices. Its r fixed points are the double roots. The only possible ambiguity outside this matching would require two points of U in a nondistinguished H-coset, already excluded.

Let an integer lift of any subset of the vertices have diameter at most Cq³ and retain at least (1/2+η)(q+1) vertices, for fixed η>0. The lift may use arbitrary representatives, and the result survives unit-affine changes of logarithmic coordinates. At least η(q+1) distinct matched pair sites survive: deleting one vertex destroys at most one pair. Their integer sums all lie in one residue class modulo g and occupy an interval of length at most 2Cq³. After division by g and translation, they are a set of positive density, depending only on C,η, in an interval of O_C(q) integers. It follows that S in the actual integer lift contains Ω_(C,η)(q⁴) ordered cubes with eight different vertices. For a direct count, embed the divided interval in a cyclic group of order at least eight times its length and at most eight times its length plus a fixed constant; the repeated Cauchy–Schwarz bound δ⁸ times the fourth power of that modulus applies, and O(q³) cubes have a vertex coincidence. Every congruence on a two-dimensional face lifts to an integer parallelogram equality since its signed four-term sum has magnitude less than the modulus. An integer cube is recovered by the three base edges. Conversely the preceding classification bounds the number of nonzero-side integer cubes above by O(q⁴), as all vertices inject into a single H-coset modulo mg. Szemerédi's theorem gives integer arithmetic progressions of every fixed length in these pair sites, for sufficiently large q. Their common differences are multiples of g. These conclusions contrast with the complete absence of 4-term nonconstant arithmetic progressions in every integer affine cubic Bose pair cloud.

## Ramification of the projective pencil under subgroup shifts

Consider the degree-two cover φ:ℙ¹→ℙ(W) taking a root to its unique vanishing pencil member. It is separable in every characteristic, as established in ShiftFibersAndCubes.md. Its rational image is B. Over the algebraic closure write θ_i=θ^(q^i), i=0,1,2,3 and let

    f(X)=(X−θ_0)(X−θ_2),    g₁(X)=(X−θ_1)(X−θ_3).

The two H-eigenpoints of the target are represented by f and g₁. Indeed scalar extension decomposes E as four evaluation coordinates at the θ_i. The two eigenspaces of the K-action on the scalar extension of W=vK have supports {0,2} and {1,3}; the displayed quadratics furnish precisely these projective polynomial points. Both are separable. In particular neither eigenpoint is a branch value. Every nonidentity translation of H fixes just these two geometric target points and acts without fixed points elsewhere.

Let Δ(T)=disc(Tf+g₁)=A₀ T²+B₀ T+C₀. Both A₀,C₀ are nonzero, and its geometric zeros are exactly the branch values in this chart. Translation by λ∈H acts by scaling T by u=λ/λ^q or its inverse depending on the ordering of the two eigenpoints. The classification below is unchanged by this inversion. Here u is in the norm-one group in F_(q²), and distinct shifts give distinct u. In characteristic two Δ has a unique root and every nonidentity shift has disjoint branch values. In odd characteristic, for u≠1:

* The two branch sets coincide exactly when u=−1 and B₀=0.
* They have exactly one common point exactly when B₀≠0 and A₀ C₀(1+u)²=u B₀².
* Otherwise the branch sets are disjoint.

Indeed subtract u²Δ(T) from Δ(uT) to locate a shared root. If B₀≠0 this forces T=−(1+u)C₀/(uB₀), and substitution gives the displayed equation. If B₀=0 the nonzero endpoints give the half-turn criterion directly.

For each h≠0 in H let r_h=|S∩(S+h)|=|B∩(B+h)|. If the branches are disjoint, the normalized fiber product of the two quadratic covers is geometrically connected of genus one. The rational-point estimate yields

    q+1−2√q ≤ 4r_h ≤ q+1+2√q+8

with the final 8 improved to 4 in characteristic two. Off the branch locus each joint split value has four rational preimages. At an individual branch value it has at most two fewer, and there are at most four branch values, or at most two in characteristic two. With precisely one common branch the characteristic is odd, and the same product has genus zero. The bounds q+1≤4r_h≤q+13 follow because all discrepancies are confined to the three branch values, each contributing at most four. These genus counts follow either from Riemann–Hurwitz or the biquadratic splitting field. At a shared tame branch over the algebraic closure the inertia still has order two.

If the branch sets coincide then r_h=r, the number of rational branch values (zero or two). Indeed two geometric quadratic covers of ℙ¹ with the same two odd-characteristic branch values differ over F_q by a constant quadratic twist. A rational isomorphism would furnish a Möbius lift of h to the parameter line. It would preserve each of the two eigenfibers, whose four different unramified preimages are θ_0,θ_2 and θ_1,θ_3 respectively. Its permutation on these four points commutes with their Frobenius four-cycle. The only commuting permutations preserving each opposite pair are identity and the simultaneous swap of both pairs. These actions already describe the identity and the original degree-two deck involution. Möbius maps agreeing on three geometric points are equal, so either choice projects to the identity on the target, impossible for h≠0. The twist is therefore nonsplit; outside the rational branch values its two covers split at complementary sets of rational points.

## Fixed-order common intersections, cubes and progressions

For k≥1 shifts h₁,…,h_k∈H whose translated branch sets are pairwise disjoint, the common split section has size

    |⋂_(i=1)^k (B+h_i)| = (q+1)/2^k + O_k(√q).

In characteristic two it suffices that the shifts be pairwise different. Over the algebraic closure the k quadratic covers are independent: at a branch of any one extension, every compositum of the other extensions is unramified, so it cannot contain that extension. The resulting degree-2^k cover is geometrically connected. Its genus is 1+(k−2)2^(k−1). In odd characteristic there are 2k disjoint tame branches with inertia two. In characteristic two each of the k branches contributes different exponent two in its degree-two cover, by Riemann–Hurwitz on that rational source; all other covers are unramified there. Both give the displayed genus. The Weil point bound applies, and only O_k(1) rational branch values change the count divided by 2^k.

For each fixed d≥3, the number of ordered modular d-cubes with all 2^d vertices distinct is

    (q+1)^(d+1)/2^(2^d) + O_d(q^(d+1/2)).

All cubes lie in the distinguished coset by the classification of transverse fibers. A pair of branch points can be matched by at most one H-element, since neither is fixed. Thus the finite set of forbidden shifts producing any branch coincidence, including 0, has cardinality at most four. For generic d-tuples of directions none of the differences between distinct subset sums lands in this finite set. The exceptional direction tuples number O_d(q^(d−1)), as fixing all but one coordinate with coefficient ±1 determines the last coordinate. Multiply by at most q+1 base choices there; the disjoint-branch estimate handles the remainder. In particular the leading coefficient for nondegenerate ordered 3-cubes is 1/256.

For each fixed L≥4, the number of ordered modular L-term arithmetic progressions with distinct terms is

    (q+1)²/2^L + O_L(q^(3/2)).

Their initial four sites constitute a nonzero-side cube with three equal directions, so all terms lie in vH. For a step h, a bad branch coincidence requires jh in the finite forbidden set for some 1≤j<L. In a cyclic group there are at most j solutions of each fixed jh=d, leaving O_L(1) exceptional steps. The other L translates satisfy the common-intersection estimate. The integer lift conclusion above gives lower bounds by density. It does not identify integer and modular leading constants.

A finite verifier checks the eigen-discriminant criterion, all H-shift point-count bounds, the matching in the cyclic quotient, and the number of rational branch values on 109 generating parameters in eight fields. This is a finite-model classification and does not resolve the unrestricted infinite integer Erdős 41 statement.
