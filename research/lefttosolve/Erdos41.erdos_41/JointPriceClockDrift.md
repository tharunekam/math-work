# Joint drift of vertex and pair-sum prices

Suppose the increasing enumeration of a nonnegative integer B₃ set satisfies a_i≤D i³. Let P_i count the unordered vertex-pair sums at most a_i, including coincident summands. Put

    b_i=a_i/i³,            c_i=P_i/i²,
    d_i=(a_(i+1)−a_i)/i²,  l_i=(P_(i+1)−P_i)/i.

Both b_i and c_i stay in a compact positive rectangle past finitely many ranks: the cubic cap and the elementary triple-sum bound give a_i≈i³. The P_i≈i² bound follows from counting vertices up to a_i and up to a_i/2. On any moving interval I=[M,N] with W=Σ_(i∈I) 1/i tending to infinity, let λ_I assign mass 1/(iW) to (b_i,c_i). Write γ_i(s) for the straight segment from (b_i,c_i) to (b_(i+1),c_(i+1)), 0≤s≤1. Spread the following growth masses uniformly over that same segment:

    α_I = (1/W) Σ_(i∈I) (d_i/i) (γ_i)_*ds,
    β_I = (1/W) Σ_(i∈I) (l_i/i) (γ_i)_*ds.

Each measure has bounded mass, by summing over dyadic rank blocks and using the endpoint caps. Extract simultaneous weak limits λ,α,β along any subsequence. The vanishing ordinary normalized increments in [StationaryRankSlopeCollapse.md](StationaryRankSlopeCollapse.md) and [AdaptiveRankSpanAndPairClock.md](AdaptiveRankSpanAndPairClock.md) mean that α and β record the escaped first moments: truncating d_i or l_i at any fixed height contributes a vanishing amount to the indicated moving averages.

## One direction field and an exact conservation identity

The measures obey β=hα for some h≥0 satisfying ∫h²dα≤C_D. For every continuously differentiable G on a neighborhood of the compact price rectangle,

    ∫ (∂_b G + h ∂_c G) dα = ∫ (3b ∂_b G + 2c ∂_c G) dλ.              (1)

Here h is the Radon–Nikodym derivative of the pair-growth measure with respect to the physical-growth measure associated with the specified chord convention. Both identities apply to every moving-window joint limit.

In particular let w=c/b^(2/3), the ratio of pair count to physical vertex value to the power 2/3. We have the equality of finite Borel measures on the w-line

    w_*[b^(−2/3) β] = (2/3) w_*[c b^(−5/3) α].                       (2)

All factors on both sides of (2) are bounded above and bounded below by positive constants depending on the cubic bounds. Consequently the two growth measures assign comparable masses to the inverse image of **every** Borel set of w-values, with common constants. This includes arbitrarily small ratio bins with positive growth mass. On the entire price plane the one-sided bound β(E)²≤C_D α(E) holds. Combining this bound and (2), there are constants κ,C>0 such that for any ratio bin E,

    α({w∈E and h≥κ}) ≥ C α({w∈E})².

Indeed β({w∈E})≥2κ α({w∈E}) for sufficiently small fixed κ by (2), whereas the part with h<κ contributes at most κ α({w∈E}). Apply Cauchy–Schwarz to the remainder. Taking G that depends on just one coordinate in (1) recovers the respective marginal transport identities.

## Proof of the joint law

Use the finite pair-window L² estimate on r≤i<2r, in the equivalent form

    Σ [1/i] l_i² / (d_i+1/i) ≤ C_D.                                   (3)

For completeness, it follows from one common bin count. All pair labels used in such rank gaps come from a prefix with at most Cr vertices. Distinct unordered pair labels X have at most 4Cr ordered pairs of labels at each nonzero difference: for a fixed marked summand x from the positive pair, the rest is a signed triple, uniquely determined when it is uncancelled. If the two pairs share a summand, the nonzero difference determines the remaining two vertices by B₂, and there are at most Cr common-vertex choices. A harmless larger absolute constant permits either orientation and repeated summands. Thus if one partitions the physical line into bins of integer length r and writes m_B for the number of prefix pair labels in bin B, then Σ_B m_B²≤C r². The diagonal contributes at most O(r²) total labels; off-diagonal pairs within the same bin have nonzero difference of magnitude <r.

To apply this bound to the disjoint successive intervals I_i=(a_i,a_(i+1)], put L_i=|I_i| and n_(i,B)=|X∩I_i∩B|. Each I_i meets at most 2+L_i/r bins. Cauchy–Schwarz yields (ΔP_i)²/(L_i+r)≤(2/r)Σ_B n_(i,B)². Summing uses Σ_i n_(i,B)²≤m_B². Since 1/i≤1/r and L_i+i≥L_i+r, this proves (3). The [finite pair-clock transport argument](FinitePairClockTransport.md) also proves the related weak-L² bound on actual physical gap measure without regularization.

The analogous inequality on any I, divided by W, has a uniform constant after enlarging the two edge dyadic blocks. Put η_I=α_I+(1/W)Σ_(i∈I) i^(−2)(γ_i)_*ds, so η_I and α_I have the same limit. Cauchy–Schwarz with (3) shows for every continuous f that |∫f dβ_I|²≤C_D∫f²dη_I. Taking limits and applying the L² representation of bounded linear functionals gives β=hα and the stated norm bound.

The exact difference identities are

    i Δb_i = d_i−(3+3/i+1/i²)b_(i+1),
    i Δc_i = l_i−(2+1/i)c_(i+1).

The fundamental theorem of calculus integrates the two components of the gradient along γ_i. Sum the differences G(b_(i+1),c_(i+1))−G(b_i,c_i) and divide by W. The telescoping endpoints are bounded and vanish in this normalization. The bounded drift terms can be sampled at (b_i,c_i): on every dyadic interval, Σ (|Δb_i|+|Δc_i|)=O_D(1) by the exact identities and endpoint growth bounds. Hence (1/W)Σ_i (|Δb_i|+|Δc_i|)/i→0 on the moving intervals; continuity of the gradient on the compact rectangle handles its substitution along γ_i. The O(1/i) coefficient errors also vanish. This proves (1). For any continuous ψ on the w range choose a C¹ primitive φ with φ′=ψ and substitute G(b,c)=φ(w). The rank drift 3b∂_bw+2c∂_cw is zero identically. The left side then gives (2).

## Two consequences on an individual stationary tangent

Let μ be a singular stationary physical tangent under the cubic cap, ν=(μ*μ)/2, and F(x)=ν([0,x]). The local L² density for ν follows from signed triple capacity by the weighted argument for the pair cloud. Then the map x↦F(x)/x^(2/3) is locally absolutely continuous on (0,∞). It takes Lebesgue-null sets to null sets, so the pushforward of μ by this ratio is singular on each compact positive window. This is a statement for each almost-sure tangent separately; a mixture over randomly varying null sets need not be singular.

If the vertex quantile Q has a positive jump from x to y at an interior rank, then the pair clock F∘Q has a positive jump there as well. Indeed x belongs to supp μ; choose a positive z∈supp μ smaller than y−x, possible from the lower cubic envelope at zero and absence of a zero atom. Small neighborhoods of x and z have positive μ-mass and their sums can be confined to (x,y). Therefore ν((x,y))>0. Both chord measures charge every individual positive macroscopic physical jump in this tangent description. No uniform lower bound on the physical density of pair sums inside each such gap follows from the argument.
