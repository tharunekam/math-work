# A quantitative four-layer contraction in the even tail

Let n>2 be even and let U_d=⋃_(j≥d)L_j be the tail of the projective modular Cayley graph, with h_d=|L_d|. For each component C fill its complete native hexagons. Use τ(C) for the remaining mod-two homology rank, k for the number of components of the union of its faces, β_A for the cycle rank of the face adjacency graph, and b₀ for the number of isolated layer-d vertices as in the W03 terminal note. For d≥1 its local difference satisfies

    |L_(d+1)∩C|−|L_d∩C|
      ≤ 2τ(C)+β_A−k−2+b₀ − ⌈|U_(d+3)∩C|/2⌉.

Consequently, as soon as every tail component has τ≤1, at every subsequent j≥d one has

    h_j−h_(j+1) ≥ ⌈|U_(j+3)|/2⌉.

In particular all comparisons with a layer three positions farther out are strict. This applies under the larger component-size threshold proved in terminal-homology-code.md. Rank one is allowed.

## Extra charges forced by depth

Write F for the number of complete native faces in C. They cover 2F+k−β_A disjoint rotation pairs {x,xs}, since each shared rotation edge is counted twice. Put S equal to the disjoint union of the layer-d vertices of within-C degree two and all vertices of U_(d+2)∩C. Every covered pair contains at least one element of S. A covered layer-d vertex has two face-neighbors in C, and a covered pair cannot have both endpoints at depth d+1 by bipartiteness.

There is additional slack at every vertex of U_(d+3)∩C. If such a vertex does not belong to a covered pair, it is an extra element of S outside all of the charges already used. If it belongs to a covered pair, its partner has depth at least d+2, and both endpoints lie in S. That pair contributes an extra element and accounts for at most two vertices of U_(d+3). Thus

    |S| ≥ 2F+k−β_A + ⌈|U_(d+3)∩C|/2⌉.

Insert this in the original degree count Δ_C=2τ(C)+2F−2+b₀−|S|. This proves the first inequality. If τ≤1, the part before the last term is nonpositive: a singleton gives −1, a nontrivial faceless component gives 2τ−2, and a component containing faces has b₀=0,k≥1,β_A≤τ. Summing and using the W03 homology injection for subsequent induced tails proves the four-layer contraction. No assumption about the parity of d or about strict signs in a local component is required beyond bipartiteness of the actual even-level graph.

## Signed consequences

Let D be the projective diameter. Once all components have τ≤1, the original signed sequence descends weakly at all j≥max(3,d) with j≤D−3, even when a positive central-sign correction falls in this interval. The signed correction to 2h has upward increments at most two, while the projective drop is at least one. Quantitatively g_j−g_(j+1)≥2⌈|U_(j+3)|/2⌉−2.

The projective final step j=D−1 is strictly descending as well: all three neighbors of each farthest vertex lie in L_(D−1), and each L_(D−1) vertex has at most two neighbors in L_D, giving 3h_D≤2h_(D−1) (when D≥2). Beyond the projective diameter the signed group has at most one additional nonempty layer. If that layer is nonempty its elements are precisely delayed negative translations; at even n there are at most two, as delayed exponents at a given radius are ±k. Since g_D≥2h_D≥2 for D≥3 by the two-cutoff formula, the signed step from D to D+1 also descends weakly. Thus under rank ≤1 the only possible signed rebound in the entire tail starting at max(3,d) is at j=D−2, and even this requires a positive sign-correction increment there. The general unimodality question at every level is still open.

A strict projective increase at any layer, even before rank drops to one, now requires the sum of the component topological terms 2τ+β_A−k−2+b₀ to exceed half the number of vertices still at least three layers beyond. The estimate retains a full deep-tail term after accounting for all native faces.
