# Local distance patterns and predecessor frequencies in actual signed spheres

Let Γ=SL₂(ℤ) with the four signed S,T letters, let G_n be its principal quotient, let g∞(d),g_n(d) be the sphere counts and Δ_d=g∞(d)−g_n(d). The quotient is length nonincreasing and every finite sphere point has at least one geodesic lift at the same depth. In particular Δ_d≥0.

## Finite comparison on complete two-sided word windows

For each finite sphere point choose one length-preserving lift, once and for all. On the integral sphere at height s exactly Δ_s elements are unchosen. For uniform integral X of length d, consider every translate uXv with |u|,|v|≤k. The probability that even one of them is unchosen is at most

    |B∞(k)|² · Σ_(max(0,d−2k)≤s≤d+2k) Δ_s / g∞(d).

Indeed X↦uXv is an injection for each fixed (u,v). Each possible image lies in one of the indicated spheres. This proves the bound by counting unchosen points, without group independence assumptions. If they are all chosen, all the heights |uXv|, identifications and labeled left/right transitions within this window agree exactly with the principal quotient. To couple with a uniform finite point, take the image of X when X is chosen and otherwise sample a new independent uniform finite sphere point. The result is uniform because each finite sphere point has exactly one chosen lift. The displayed expression bounds the total variation distance for the entire array of heights and equalities. With only left (or only right) translates replace |B∞(k)|² by |B∞(k)| and the height span by [d−k,d+k].

The power-saving congruence bound in typical-prefixes.md refined by geometry/lyapunov-prefix.md gives Δ_s ≤ C n^(−η)φ^s for all s≤c′log n, for any fixed c′<3/(4μ−log φ). Subtract the ball counts to get the sphere bound; the bounded signed corrections disappear identically in the initial injective range and are negligible at positive logarithmic radii. Since g∞(d) is comparable to φ^d, the two-sided error is O(n^(−η)φ^(4k)). For any fixed c<3/(4μ−log φ), choose c′>c below the threshold and then choose a fixed ε>0 with 2ε<c′−c and 4ε log φ<η. Simultaneously for all d≤c log n and k≤ε log n, the entire two-sided radial diagram agrees in this coupling except on an event of probability O(n^(−η′)) with some η′>0. In particular c=5.3374 is permitted. The window size grows with the level.

## One-edge strict and equal-distance counts

For a marked j, integral strict-side counts Q∞(d) are independent of j by bipartiteness and the edge-exchanging isometry. Their values are 1,3,4F₃,4F₄,…, i.e. 4F_(d+1) for d≥2. Let Q_j,H_j be the corresponding finite strict-side and equal-distance counts. Then, at every n and d,

    0 ≤ Q∞(d)−Q_j(d) ≤ Δ_d+Δ_(d+1),        H_j(d) ≤ Δ_(d+1).

Every chosen lift of a finite strict point is integral-strict. From an integral strict point x of length d, its neighbor j⁻¹x has length d+1. If x is chosen yet its image fails finite strictness, this neighbor shortens, and hence is unchosen in the next integral sphere. The two error terms follow by injectivity of translation. At a finite horizontal point, its chosen lift cannot have its j⁻¹ neighbor in the integral sphere d−1 by nonexpansion; it must be at d+1 by integral bipartiteness. This proves the sharper horizontal inequality. Thus, uniformly in the preceding 5.3374-logarithmic range, both signed strict-side families grow strictly between successive radii for large n (keep a slightly larger c′ for the next radius), and the horizontal fraction is power-small. At k=1 these estimates also transfer any chosen incidence test on the two-sided unit neighborhood.

## Explicit one-vertex predecessor law

In PSL₂(ℤ) write the mask of predecessors in the three directions s,t,t⁻¹ at an integral sphere point. For d≥3 the exact counts are

| Inward directions | Number of projective sphere vertices |
|---|---:|
| s alone | 2F_(d−1) |
| t alone, or t⁻¹ alone | F_(d+1) for each sign |
| s,t or s,t⁻¹ | F_(d−2) for each sign |
| both translations, all three, or none | 0 |

The infinite projective sphere sequences h_d=2F_(d+2) (d≥2) saturate the canonical shortlex Fibonacci bound for d≥3. Each parent at those depths consequently realizes its sole possible translation child. At d=2 this holds by checking the six explicit words. Thus two simultaneous translation predecessors are impossible. The edge-exchanging symmetries and bipartiteness give exactly q(d−1)=2F_d predecessors for each individual marking when d≥3, by h=(1+z)q. At depth d there is at least one predecessor. Reflection exchanges t and t⁻¹. Writing U,V,W for the numbers with only s, only one specified translation, and s plus that specified translation, we obtain U+2W=2F_d, V+W=2F_d, U+2V+2W=h_d. This gives the table.

For the signed integral group almost every lift duplicates a projective vertex and replaces its s-direction by two signed rotation directions of the same height. The exceptions per sphere are O(1), since only the pure translation projective cycle can have unequal signed lifts, and among the vertex and its neighbors only translations of exponent magnitude in [d−3,d+3] or their marked translates need be excluded. Now fix 0<a<c≤5.3374. For a uniform vertex in any actual signed principal sphere with a log n≤d≤c log n, the probabilities of exactly one, two, and three inward marked neighbors are respectively

    φ⁻¹ + O(n^(−δ)),     φ⁻³ + O(n^(−δ)),     φ⁻⁴ + O(n^(−δ)),

with a positive δ depending on a,c. The remaining degree patterns and all horizontal edges have probability O(n^(−δ)); the uniform finite-to-integral comparison keeps every incidence simultaneously. The one-parent class is typically a single translation, the two-parent class consists of both signed rotations, and the three-parent class consists of those rotations and one translation. The expected change in word length under one uniformly chosen marked letter tends to 2/φ−1=√5−2 at a power rate throughout this range. In particular local maxima are power-rare even in levels where they genuinely occur inside the increasing part of the original sequence. These angular estimates do not control the final spheres in the root conjecture.
