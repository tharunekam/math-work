# A cross-distance gap and forests beyond a long single-group segment

Partition a finite planar set S into nonempty groups. Let M be its largest distance between different groups. Fix two sites p,q in one group A, at distance d. Every site outside A belongs to the lens of the two closed radius-M disks about p,q. If m is the segment midpoint, the parallelogram identity gives

    |x−m|² ≤ M²−d²/4

for each such site x. In particular all outside distances are bounded by 2√(M²−d²/4). If d>√3 M there are no outside pairs of length M. Every cross M-edge then meets A. It belongs to the bichromatic farthest-pair graph of A versus its entire complement, which has at most |S| edges by Dumitrescu–Guha, Theorem 3(i) (the cases |S|≤3 are immediate). This argument does not presume that the complement has diameter ≤M.

Suppose positive inner and cross distances occupy disjoint palettes. The largest inner distance is rare: in each group attaining it, the diameter edge bound is at most the group size, and all such groups are disjoint. Under the gap above M is also rare and is a distinct second distance. For a normalized stable residue partition in characteristic 5, equality d=√3 M is impossible for an inner d and cross M: d² has zero residue, while 3M² has nonzero residue. Thus any one-rare configuration in that chart satisfies D<√3 M, where D is its largest inner distance. This remains informative when one or more other inner levels exceed M.

## A sharper graph restriction without the √3 gap

Already when d>M, any pair of outside sites at distance at least M lies on strictly opposite sides of the line through p,q. To see the strict estimate, normalize M=1 and set p,q=(±d/2,0). The lens is described by

    x²+y²+d|x|+d²/4 ≤ 1.

Because d>1 this is a compact subset of the interior of the lens of the unit disks centered at (±1/2,0). In its upper half one has |x|<1/2 and 0≤y<√3/2, so the entire upper half is also strictly inside the unit disk centered at (0,√3/2). These three disks define the width-one Reuleaux triangle. Its diameter is one: each boundary point on an arc is at distance one from the opposite defining vertex, the two parallel supporting lines normal to that radius being one unit apart. The same supporting-line description at each corner follows from the arc opposite it. All points of the indicated compact half-lens lie strictly inside each of the defining disks, hence in the interior of the Reuleaux triangle. Its diameter is therefore strictly smaller than one. Reflection gives the same conclusion in the lower half, including the dividing line.

Consider distinct other groups B,C. Write B⁺,B⁻ and C⁺,C⁻ for their upper and lower points. Points on the dividing line have no M-neighbors outside A and can be removed for the count. Every B–C pair at distance M belongs to one of the disjoint sets B⁺∪C⁻ or B⁻∪C⁺. Within each set, same-side distances are <M by the half-lens estimate, and all opposite-side distances are cross-group distances ≤M. Its M edges are ordinary diameter edges. Their graph is bipartite and contains no cycle, because a straight-line plane diameter graph is a thrackle and has no even cycle (the Hopf–Pannwitz diameter-graph property). Therefore the B–C graph of distance M is a forest. In particular it has at most b+c−1 edges, with a further one-edge saving when both sign pairings are nonempty and no other isolated sites are counted. Without a longer third-group segment, an arbitrary bichromatic maximum graph need not be a forest.

Sources: A. Dumitrescu and S. Guha, “Extreme Distances in Multicolored Point Sets”, Journal of Graph Algorithms and Applications 8 (2004), Theorem 3, https://www.emis.de/ft/51034. The lens estimates and the third-group forest reduction are the elementary arguments above.