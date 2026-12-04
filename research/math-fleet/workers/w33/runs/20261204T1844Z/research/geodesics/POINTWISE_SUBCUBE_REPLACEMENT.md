# Pointwise extremal deficit of every coordinate subcube

Let H be a global maximum-edge square-free graph in Q_n. For any coordinate subcube T≅Q_m of codimension k=n−m let c_H(T) count the retained ambient cut edges and M_m=ex(Q_m,C4). Then

    0 ≤ M_m−e_H(T) ≤ c_H(T)/2 ≤ k 2^(m−1).                         (1)

There is no averaging over T, dimensional subsequence, or local minimum-energy assumption. Write b_m=2M_m/2^m=mρ_m, where ρ_m is the extremal edge density for m≥1. The corresponding deficit in mean degree is pointwise at most k. This improves the earlier general k 2^(k−1) bound from nonnegativity of the average deficit; the flat-subsequence o(1) mean-degree deficit for typical fixed-codimension restrictions remains stronger on its own narrower domain.

## Replacement and all face cases

Install a maximum-edge Q_m graph G inside T and leave H on the complement of T. Retain only cut edges belonging to H. Choose the cut edges whose inside endpoints lie in the heavier of the two parity classes of T, with parity measured on its free bits. This retains at least c_H(T)/2 crossing edges. No square is full in the trial graph:

* A square entirely inside or entirely outside T is handled by G or H, respectively.
* A square meeting T in exactly one vertex has no internal T-edge; every surviving edge of this square already belongs to H.
* A square meeting T in exactly two vertices meets T in an edge. Its two crossing edges start at opposite inside parities, so at most one survives.
* Three-vertex and opposite-corner intersections cannot occur for a coordinate subcube: intersecting a face with another coordinate subcube gives the empty set or a coordinate subface.

Global optimality now implies (1) by edge accounting. Each of the 2^m vertices has k possible crossing edges, giving the last bound. One can even choose the heavier parity separately for each fixed coordinate j: the two crossing edges of a face meeting T in an edge have the same fixed coordinate j. This replaces c_H(T)/2 in the deficit bound by the sum over j of the smaller retained boundary count in its two inside parities.

The exact best boundary retention has a matching description. For fixed direction j, let C_j be the sites of old crossing-j edges and F_j the original graph on the neighboring parallel subcube, translated back to T. A set P_j⊆C_j can be kept exactly when it is independent in (G∩F_j)[C_j]. All possible new full mixed faces are precisely the conflicts just described, and distinct j do not interact. Hence the loss can be bounded by the sum of the minimum vertex-cover sizes of these bipartite conflict graphs, minimized over maximum replacements G. The simpler parity bound needs no matching theorem.

## Uniform restrictions and a density certificate

For m≥1 the restriction density obeys

    0 ≤ ρ_m−ρ(H[T]) ≤ k/m.                                        (2)

Consequently, along every sequence of exact maximizers H_n, **every** coordinate subcube of codimension k=o(n) has density tending to the limiting extremal density λ. The choice of the subcube, including its fixed bit values, can depend arbitrarily on H_n. More generally (2) holds with an additional 2Δ/2^m in the mean-degree deficit for a parent graph within Δ edges of global optimum; density deficits in the parent alone do not control arbitrarily tiny fibers.

Suppose now that some coordinate's retained-edge indicator in a global maximum admits a positive certificate fixing k other bits. Inside the resulting m=n−k subcube T, all 2^(m−1) edges of this coordinate are present. Its two (m−1)-facets cannot both retain the same horizontal edge, since that would complete a mixed square. Therefore

    e_H(T) ≤ 2^(m−1)+(m−1)2^(m−2)=(m+1)2^(m−2).

Apply (1), use ρ_n≤ρ_m, and obtain

    (2ρ_n−1)(n−k) ≤ 2k+1.                                        (3)

The coefficient comparison with the earlier cylinder bound is direct: (3) gives (2ρ_n−1)n≤(2ρ_n+1)k+1≤3k+1. Solving (3) gives k≥[(2ρ_n−1)n−1]/(2ρ_n+1). Any fixed positive limiting excess thus forces every certificate of openness in every maximum to fix a positive proportion of other bits. A positive certificate of sublinear size in even one global maximum along an unbounded dimension sequence would suffice for the conjectured upper density, by monotonicity. No existence of such certificates has been shown.

If p_j is the open fraction of the same certified direction in the neighboring parallel face across fixed bit j, each such open edge forbids retaining both crossing-j edges at its endpoints. Since the certified-direction edges form a matching, |C_j|≤2^m−2^(m−1)p_j. Keeping the original boundary count in (1) gives the sharper (2ρ_m−1)m≤2k+1−Σ_j p_j. No universal positive lower bound on these neighboring p_j is assumed.

The facet argument is entirely about extremal edge counts. It neither implies energy minimality inside T nor establishes that every dense arbitrary cube graph contains an almost-full-dimensional subcube of persistently open parallel edges. No upstream root proof is claimed.
