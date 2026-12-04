# Independent review of the sharp and sparse diameter-star theorems

Both statements pass an independent proof review in their stated scopes. The argument applies to arbitrary distinct real planar sites until invoking minimality in the no-three-collinear problem.

| Reviewed source | SHA-256 |
|---|---|
| `diameter_degree/sharp.md` | `00f11381e17e9829bcf171ab9e3bd2b6c960f5ee2f6af5d60efc52cb7e6ad992` |
| `diameter_induction/sparse_diameter_arc.md` | `d6941e58fff14c3a9a45d625035b90c98d80110c73ce65ca3c6d255dc222ab60` |
| `color_cover_induction/linear_connectivity.md` (real-angle inverse difference lemma) | `ace0f61c3756f5b7efd23e997e5c7f7056599392e5e9a9b2c99d04c6bc3d13aa` |

The diameter star fits in one closed 60-degree arc because the arguments, lifted relative to one neighbor, have range at most 120 degrees and the pair of extremes has minor separation at most 60 degrees. At equality in the bound of \(d+1\) neighbors, subtracting the second least argument instead of the least leaves all but the greatest positive angular difference, in order. The neighbors form the complete evenly spaced arc, and the largest chord must be the diameter. For an interior-radius pin put \(c=(1-r^2)/2\). The smallest possible value of \(1-(c+r\cos u)^2-r^2\sin^2u\) is \(c(1-r)(3-r)/2>0\). This proves both smoothness of the inverse cosine and strict contraction. A pin distance shared by all the arc sites forces the center by ordinary trilateration. The converse works already at \(d=2\) and has no collinear triples.

For the sparse result the additive inverse lemma's primitive integer projection preserves the finite difference count and maps the generated subgroup onto the integers. In free rank at least two its occupied span grows arbitrarily large, contradicting Lev–Smeliansky. Thus \(M\le 2g+1-k\). Removing the original grid holes and the at most \(e=d-g\) exceptional pins creates at most \(M+1-k+e+1\) runs. Each run contributes at most one if all pinned distances are distinct. This implies \(3k\le 2d+3\), incompatible with the stated hypothesis \(3k\ge2d+5\) that also guarantees the additive inverse threshold. Every extra site therefore lies on a bisector through the star center, and only the cone-facing ray respects the diameter. Within the cone the squared-distance bound \(R^2+r^2-rR\) is strictly below one whenever \(0<r\le R\le1\) and at least one radius is below one. Only the extreme unit pair can be a diameter away from the star center. The resulting two-vertex cover contradicts minimum-cardinality failure at \(n=2d+2\).

The cone argument also gives its direct contrapositive. Whenever the diameter graph has vertex-cover number at least three, every star with at least two neighbors has a noncentral site outside the closed sector they span. Its pinned distances to these neighbors are pairwise distinct. Neither the cap on maximum degree nor this geometric condition excludes the remaining diameter graphs.
