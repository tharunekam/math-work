# Checkpoint 10: reconstruction and diameter restrictions

**JSP-000899 / Erdos1082.erdos_1082.parts.i remains unsolved.** These are reviewed ordinary mathematical results. The five authentic checked Lean helpers remain as recorded in checkpoint 9; this checkpoint adds no full Lean proof and no original-target acceptance. No prize registration, original solution PR, upstream merge or award has occurred.

## Reconstruction from half-sized cores

Let a no-three-collinear planar set have d positive distances, and let a subset B have m sites and e of those lengths. If m>=2(d-e)+3, the entire labeled equality-pattern realization is uniquely determined by the fixed core. Its coordinates in a core affine basis and every squared length lie in the core squared-distance field. The elementary mechanism is exhaustive: an omitted point either has three anchor distances already in that field, or three anchors at a common missing distance. Subtracting the squared equations determines the point in the first case; intersecting perpendicular bisectors determines it in the second. See [arbitrary-core reconstruction](theory/global_bridge_recovery.md) and [root review](diameter_induction/root_review.md).

For a smallest counterexample with n=2d+2, **every d+2-site subset** satisfies that condition. Every d+1-site subset determines the whole squared-palette field up to extension of degree at most two: one omitted site is determined by a known circle and an equal-hit bisector, and adjoining that site triggers the preceding reconstruction for everything else.

When d is odd and d>=9, **every d+1-site subset already has exactly the full squared-distance field**. The [even-half-core theorem](theory/global_bridge_even_core.md) proves this without an external convex equality classification. If every outside site escaped the field, tight counting would force enough parallel pairings to put the core on its convex hull. Edge recurrences turn these pairings into Euclidean reflections and force a regular polygon. The spoke spectra of the outside points are positive affine copies of a symmetric cosine set; overlap in all but one value makes those copies equal. The outside points become a second regular polygon. A palette-field count forces equal radii, and their union has one distance too many. The [independent root review](theory/global_bridge_even_core_root_review.md) checks this proof at SHA-256 `f2eee2efb7589a511f623b93d6d533f5b9c6f067c05ec8afa6fa50cd7161b4a2`.

These results concern reconstruction from a *fixed* core. They do not prohibit variation of the core, force its field to have bounded degree, or bound its multiplicative rank.

## Diameter geometry

**Sharp maximum-degree classification.** In any planar set with d>=2 positive distances, a vertex incident to d+1 diameters forces the entire set to be that vertex and d+1 equally spaced neighbors on a sixty-degree unit arc. Thus the set has exactly d+2 sites. The [proof](diameter_degree/sharp.md) does not assume no three collinear in its necessity direction. An interior-radius point induces the strict contraction f(u)=acos((1-r^2)/2+r cos u); consecutive angles on a chord grid must have identical images and hence force the already present center.

**A sparse version gives a two-vertex cover.** If a diameter star has k neighbors and 3k>=2d+5, the same contraction combined with the real inverse difference-set lemma puts every site inside its sixty-degree sector. All diameter edges then meet the star center or one extreme neighbor. Therefore a smallest counterexample has

    maximum diameter degree <= floor((2d+4)/3).

The [complete proof](diameter_induction/sparse_diameter_arc.md) and [independent review](diameter_degree/sparse_independent_review.md) retain all thresholds. At the first unresolved size n=18,d=8 this bounds maximum diameter degree by six. The theorem does not exclude a diameter matching.

**Regular odd cycles cannot carry many leaves at a small palette.** A regular odd diameter cycle on m vertices with one attached site forces at least m-1 global lengths. Two attached sites force at least m. The [attachment proof](diameter_induction/regular_cycle_attachment.md) places the smaller leaf-to-polygon distances strictly between successive original chord lengths; the distance between two leaves lies in one further gap. It is valid already at m=3. Both the [independent geometric audit](theory/global_bridge_diameter_reviews.md) and the root review check the endpoints and strict inequalities.

**All diameter endpoints have monotone distance chains.** The [endpoint-chain proof](diameter_induction/endpoint_chains.md) applies to bipartite diameter graphs as well as odd cycles. Diameter neighbors form a contiguous block in convex order, and distances increase strictly towards that block from either direction. It also gives an exact cover formula for an odd cycle with leaves and restricts the cases in which the cover is as large as d-1. Low-degree matchings and shorter nonregular cycles remain possible under these arguments.

## A rich circle controls the whole multiplicative group

The [rich-circle inverse theorem](multiplicative_rank/rich_circle_inverse.md) starts with any k sites on a circle, sets H=ceil((d+1)/k), and states an explicit very large threshold K(H). Above it, all noncentral sites belong to a common complex multiplicative group of rank at most 16H, and the whole set has at most 4H nonzero radii about that circle's center. With a noncentral off-circle point it gives

    2d >= n+k-1-4H-L(16H)*4H*(4H+1),

where the displayed L is an explicit Evertse–Schlickewei–Schmidt constant. Thus it supplies a k/2 surplus above half the cardinality at fixed H, up to a constant depending on H.

The proof uses Ruzsa's sumset-dimension inequality on signed angular lifts, exact disjointness of pin palettes in different phase cosets at one radius, bounded intersections at distinct radii, and the previously reviewed four-term unit-equation argument. The [independent review](multiplicative_rank/rich_circle_inverse_independent_review.md) and [root review](multiplicative_rank/rich_circle_inverse_root_review.md) passed. This theorem does not improve the separately reported sublinear rich-circle threshold for proving the half-distance inequality. The current Yu comparison is explicitly attributed to the deposited abstract as indexed at aiXiv; no fresh PDF verification or priority claim is inferred.

The original arbitrary-set obstruction remains: with 2d+2 sites and d distances, pigeonholing supplies only three sites on one centered circle. It does not supply bounded H or a sufficiently rich circle. The new conditional theorem leaves that case open.

## When a failed reconstruction forces a genuine circle

The [approximate-reflection theorem](theory/global_bridge_reflections.md) gives a geometric consequence of a stalled core reconstruction. With g=2(d-e)-m+4 and m>12g, the bisectors forced by omitted points act as reflections that preserve all but at most g core sites. Their axes must concur: otherwise a composition of at most six reflections gives a nonzero translation preserving too much of the core, which would create a collinear triple. Counting images under the concurrent reflections forces an explicitly large occupied circle. The [root review](theory/global_bridge_reflections_root_review.md) checks the defect calculation, the necessary rounding, and the quantitative combination with the rich-circle theorem.

For sufficiently large hypothetical counterexamples, every core with 25m>24d+60 consequently reconstructs the whole squared-distance field and all affine coordinates. The source supplies an explicit threshold. This improves the reconstruction conclusion; it does not prove that arbitrary configurations must fail reconstruction, so it gives no complete contradiction.

## Coordination and next work

The new operations registry was independently inspected at immutable head `7b5d7a82cb6e1fd94523da1ba1427c451aebe31d`, revision118. It had no competing owner for this target. Its unclaimed imported row `lefttosolve:JSP-000899` points to the same old W05 checkpoint and is an alias of this Justin problem. It must not be treated as another target. The [alias audit](coordination/operations-alias-audit.json) preserves the exact observation. The refreshed fleet instructions allow the current legacy owner to finish its exact claim; the continuation task now has the complete current document paths and the alias guard.

The completed [bounded alternative-target reassessment](coordination/alternative_target_reassessment.md) checked five candidates against original quantifiers and current work. It established no materially easier complete prize route. No second target has been claimed. The unrestricted implication that would force every counterexample into a proved obstruction remains unproved. There is no publisher-ready marker: the whole original statement still needs a proof and authentic full verification before submission.
