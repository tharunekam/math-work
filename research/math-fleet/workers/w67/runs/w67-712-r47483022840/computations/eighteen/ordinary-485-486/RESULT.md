# The top two ordinary edge counts at eighteen colours

Every eighteen-vertex tetrahedron-free 3-graph with 486 ordinary edges has all vertex degrees 81. Deleting any point gives at most 405 edges, which forces degree at least 81. The total degree is exactly 18·81. Deleting two points of codegree c gives 324+c edges on sixteen vertices, so c≤11.

We regenerated the complete order-eighteen extremizers from the 2,028 published seventeen-vertex 405-edge types. For each old vertex x in a parent with ordinary degree p(x), the new link needs degree exactly 81−p(x). A parent pair of codegree 11 cannot be used. To select the next link row, choose its required number of neighbours among all currently allowed ones. Pairs between two of the chosen neighbours are forbidden whenever they form an old ordinary edge with this row vertex. A vertex whose remaining degree equals its remaining number of eligible partners forces every such pair. Every legal extension survives these steps. The search visited 1,304,312 nodes and found 48 labelled extensions. Full vertex permutation checks gave sixteen isomorphism classes.

The sharp arc maximum equals 108 on all sixteen 486-edge types. For the prior complete catalogue of 823 types with 485 ordinary edges, exactly 780 have maximum 108. The other 43 have maximum 107. A 109-arc search failed on every one of the 823. The ordinary input is Git blob 263470ef8d81a4399c1f280f2994a9ce19b49e9b in the earlier order-nineteen work. All these claims have native computations.

## Consequence for the seventeen-colour frontier

In the sole surviving E404/A102 case, write p for the ordinary vertex degree, d for its outgoing arc count, b for its blank degree, and hᵥ for the number of nonfork holes through the vertex. Write d=6+u, so the deviations sum to zero. Let H be the total holes. Fork counting gives Σu²/2=21−H. Counting missing triples through a vertex gives

    p=55+5b−hᵥ−u(u+1)/2−Σ(incoming j) uⱼ.

Duplicating this vertex gives 404+p+d ordinary edges and 118−b arcs on eighteen colours. The ordinary cap 486 gives p+d≤82. Therefore

    5b ≤ 21+hᵥ+u(u−1)/2+Σ(incoming j) uⱼ.

For integer t, t≤t(t−1)/2+1. The sums of t(t−1)/2 over all seventeen vertices equal 21−H. There are 10−b−u incoming arcs, and hᵥ≤H. Consequently 6b+u≤52. Since u≥−6 this implies b≤9. Every such duplication therefore has at least 109 arcs and cannot have 485 or 486 ordinary edges. We conclude **p+d≤80 at every vertex**. Repeating the integer inequality with this sharper ceiling gives 6b+u≤50. These are necessary conditions on the remaining seventeen-colour configuration.
