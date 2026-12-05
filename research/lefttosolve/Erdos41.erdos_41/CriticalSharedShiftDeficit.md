# Strict macroscopic-shift deficit at critical cubic size

Let Q₁,Q₂,Q₃ be disjoint finite subsets of an integer B₃ set A. Use the notation of MacroscopicSharedShifts.md for colored triple-sum translates at a nonzero displacement t outside A−A. Let r be the number of uncancelled colored pair records, kᵢ their number of positive vertices in Qᵢ (also the number of negative vertices), nᵢ=|Qᵢ|, hᵢ=nᵢ−kᵢ, and Dᵢ=diam(Qᵢ). For empty classes put Dᵢ=0. Then

    3r|t| ≤ Σᵢ [3hᵢDᵢ − 2P(hᵢ)],
    P(h)=3C(h+1,4)+2C(h+1,3)+C(h+1,2)−h.

Here C denotes the binomial coefficient. One may replace hᵢ by min(hᵢ,kᵢ) in the entire bracket for any individual color. The loss quantifies a restriction on packing many unused vertices near the two endpoints of a color interval.

In particular, assume all colors have size m≥1, and set D=max Dᵢ>0, τ=|t|/D, η=m³/D, and x=B(t)/m². There are exactly m shared colored-triple lifts of every pair record, so x=r/m. One has the implicit bound

    xτ ≤ (3−2x)(1+1/(12D)) − η(3−2x)⁴/324

and the explicit bound

    x ≤ 3/(2+τ) − η τ⁴/[4(2+τ)⁵] + 1/[4D(2+τ)].

For any sequence with m→∞, τ→τ₀>0 and liminf(m³/D)≥η₀>0, the limit superior of x is at most

    3/(2+τ₀) − η₀ τ₀⁴/[4(2+τ₀)⁵].

In particular, the unrestricted sharp constant from MacroscopicSharedEnvelope.md cannot be approached with positive m³/D for 0<τ₀≤1, nor at τ₀=1+1/j for integer j≥1. Equivalently, saturation at one of these ratios forces m³/D→0. This addresses an additional cubic-size hypothesis on the finite color classes. The displacement remains outside A−A, and the estimate does not settle the original infinite B₃ question.

## Endpoint packing

Write W(j)=j+jC(j,2). The signed interval packing theorem from IntervalPacking.lean gives 3L+1≥W(j) for j vertices of a B₃ set in an interval of diameter L. To see the count directly, use all j single elements and all sums x+y−z where the unordered pair {x,y} with repetitions avoids z. For each z there are C(j,2) such pairs. A collision between a signed sum and a singleton reduces to a B₂ equality forcing z∈{x,y}. A collision x+y−z=x′+y′−z′ gives the triple multiset equation {x,y,z′}={x′,y′,z}; avoidance forces z=z′ and then identifies the unordered pair. All these signed values fit in an integer interval of diameter 3L.

For an h-element subset of one color the j-th vertex ordered from the left is at least (W(j)−1)/3 away from the left endpoint, and the analogous bound holds from the right. For two h-element subsets S,T in one color of diameter Dᵢ this gives

    ΣS − ΣT ≤ hDᵢ − (2/3)Σⱼ₌₁ʰ(W(j)−1)
             = hDᵢ − (2/3)P(h).

The identity follows from jC(j,2)=3C(j,3)+2C(j,2) and the hockey-stick binomial identities.

Per-color positive and negative sets of vertices used in the r records have equal cardinality kᵢ and consist of distinct elements, by B₃ as proved in MacroscopicSharedShifts.md. Their contribution to the total displacement r|t| also equals the sum of the unused vertices on the negative side minus the sum of the unused vertices on the positive side. Taking h=hᵢ in the last bound proves the displayed finite inequality. Directly taking the two used sets instead gives the alternative h=kᵢ.

## Normalization

Write Q=Σhᵢ=3m−2r. For every integer h≥0,

    P(h) ≥ (h⁴−h)/8.

After multiplying by 24 the difference is h(h−1)(2h+11)≥0. Also Σhᵢ⁴≥Q⁴/27 by convexity. It follows that

    r|t| ≤ QD − (Σhᵢ⁴−Q)/12 ≤ Q(D+1/12)−Q⁴/324.

Dividing by mD proves the implicit inequality. The basic flux bound r|t|≤QD gives x≤3/(2+τ), whence 3−2x≥3τ/(2+τ). Substituting this lower bound into the loss term and the upper bound 3−2x≤3 into the finite correction yields the explicit estimate. Finally D→∞ with m by triple-sum packing, which gives the claimed limit.

## Exhaustive finite checks

The companion verify_critical_shift_deficit.mjs constructs the first 12 elements of the greedy integer B₃ sequence from 0 and searches every balanced three-coloring of its first 6, 9, and 12 elements. It verifies the two integer inequalities at every positive displacement outside A−A having a pair record. The 34,650 colorings with m=4 give 7,087,200 such coloring–shift pairs. In 632,124 of them the explicit correction already yields a strictly smaller real bound at this finite size. A coloring is labeled, so permuting color names gives another coloring.
