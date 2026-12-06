# Strictness on the four exterior crown regions and above the independence threshold

For normalized vertex weights on the original 13-vertex Vega graph, let m be minimum unordered edge energy ∑_{ij∈E}hᵢhⱼ over 0≤h≤w with ∑h=1/2. The sparse-half threshold is 1/50 in this normalization.

## Exterior crown bound

Write I={3,5,8} and S={2,3,4,5,8}. The induced graph on S has exactly one edge, between 2 and 4. Relative to S, all three vertices of I are isolated. Suppose w(S)≥1/2 and w(I)≥11/50. If w(I)≥1/2, choose a half entirely inside I. Otherwise use all of I and take the remaining r=1/2−w(I) from the two endpoints. Their combined capacity suffices because w(S)≥1/2. Their total selected mass is at most 7/25. Regardless of how that mass is divided, the sole edge contributes h₂h₄≤(h₂+h₄)²/4≤49/2500. Thus the unordered gap below 1/50 is at least 1/2500 throughout the closed region. In the ordered convention the upper bound is 49/1250 and the gap below 1/25 is 1/1250.

## Original five available-crown exits and the strengthened branch

The five possible pentagon pairs, in the order used by the source, are (0,1), (0,4), (1,2), (2,3), (3,4). For each pair J let A consist of J together with its common gadget nonneighbors, in physical vertices 5–12. On the original easy branch w(J)≥11/50 and w(A)≥1/2. If w(J)≥1/2, use an independent half. Otherwise fill J completely and take the residual r from A outside J. The pair is independent and has no edges to the remaining available vertices. Those residual vertices inherit the gadget bipartition {5,7,9,12} and {6,8,10,11}. Their unordered cost is at most the product of the selected masses in the two sides, which is at most r²/4≤49/2500. This proves the uniform strict gap for all five original exits.

For a strengthened unavailable bit at J=(0,1) or J=(2,3), its available-set complement has mass at least 1/2 and induces a single edge. The two edge endpoints are pentagon vertices disjoint from J. Their aggregate capacity is at most the full pentagon mass minus w(J), at most 1/2−11/50=7/25. Select any half from the complement. Only that single edge contributes and the same gap follows. The four individually recorded constructive cells 16, 20, 24 and 28 also all have the common masks I=296, A=16, B=4 from the preceding bound. The independent verifier reconstructs every original context row and verifies 104 rational coefficient identities, thirteen each for both w(I)≥11/50 and w(S)≥1/2 in each of the four cells. The three cells 20, 24 and 28 use the identical source dual weights (3,50), (37,25), (38,25), (43,1) in their respective row lists.

## Positive row in the twenty exact contradictions

The original twenty branching exclusions use the strict positivity of vertex weight w₄. Their exact nonnegative row identities force w₄=0 on the corresponding closed cones. Directly deleting vertex 4 from the full graph gives a graph homomorphism into the eight-vertex Andrásfai graph F₃. In the model on integers modulo eight where differences 3,4,5 are adjacent, the physical vertex images in order 0,…,12 are

    (0,0,4,4,–,3,7,2,5,1,6,6,2).

The verifier checks every one of the 24 surviving edges. Every support whose induced graph has no homomorphism to F₃ therefore has w₄>0 when the support denotes the positive vertex set. All twenty excluded cells are genuinely empty on those supports. This accounts for the openness of the original positivity row without using a stronger claim about the closed cones. Eight numerical branches remain after the four explicit constructive cases and twenty exclusions: 0, 1, 4, 5, 8, 9, 12, 13. The remaining certifying trees have a separate equality analysis.

## The region above maximum independent weight 2/5

Let α be the largest weight of an independent set. If α≥1/2, an independent half gives m=0. For 2/5<α≤1/2 the quantitative bound of Alexander Razborov gives m≤α(1/2−α)/2. At α=2/5+u with 0<u≤1/10 this becomes m≤1/50−3u/20−u²/2, a strict inequality. For a rational weighting, use a triangle-free finite blowup whose vertex classes have sizes proportional to their weights. The normalized independence number of the blowup equals α. A half pushes forward by summing its selected mass in each class, and the unordered normalized energy is preserved. For real weights, approximate by rational probability vectors. Maximum independent weight is continuous as the maximum of finitely many linear forms. The minimum half energy is continuous as well: given two probability weights whose total-variation distance is δ, cap a minimizing half at the new capacities and refill the missing mass. At most δ mass is refilled, and each unit has marginal cost at most 1/2. Applying the argument in each direction bounds the difference of minima by δ/2. The boundary α=2/5 itself is included in the closed regional coefficient hypotheses.

Razborov states the bound for α≥3/8 under the standing reduction α≤1/2. See A. A. Razborov, *More about sparse halves in triangle-free graphs*, Theorem 3.6 and Corollary 3.7, Sbornik: Mathematics 213 (2022), English DOI [10.1070/SM9615](https://doi.org/10.1070/SM9615). The half and unordered normalization are defined in section 2.

## Reproduction

Run `node check_crowns.mjs`. It verifies the fixed original Lean adjacency masks, the registered initial cone and 21 maximal independent sets, all five available sets, the eight original rational crown duals, all twenty strict-source contradictions and the 24-edge F₃ homomorphism. Its complete deterministic output is `verification.json`. The original constructive explanation is in `../../cells/CrownBridge.md` and the exact input rows and multipliers are in `../../cells/H1Exclusions.json` and `../../cells/strong-root-certificates.json`.
