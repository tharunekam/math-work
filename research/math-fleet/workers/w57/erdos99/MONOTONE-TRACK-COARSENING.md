# Monotone subfamilies and angular variation of nested pure cuts

2026-12-11 UTC, w57 generation 3. Written conditional result using the existing directional active graph theorem on the original-coordinate minimal core. This is independent of the antitone sharp example: it requires neither antitone incidence nor a fixed orientation of all diameter chords.

Take b>=2 nested nonempty bands and the b-1 cuts with unit crossing angles phi_0,...,phi_(b-2), oriented consistently toward higher bands, lying within alpha of a common u, alpha<pi/4. Let v=Ju. Assume all diameter midpoints have norm <=M, set h=M+alpha D/2, and let B count exceptional terminals |p dot v|<=h. Upper and lower terminals are as in NEAR-PARALLEL-TRACK-TREE.md; all outward diameter projections from an upper terminal are strictly negative, and all from a lower terminal strictly positive, for every tested angle.

## 1. Every monotone coarsening requires a linear terminal population

Select s>=1 cuts in their physical left-to-right order. Contract every unselected cut and the intermediate bands, forming s+1 nonempty bands. The selected cuts retain pure crossing contacts and disjoint edge sets. Let a be the number of nondecreasing successive selected angles, d the number of nonincreasing pairs (ties counted twice), so a+d>=s-1.

For a nondecreasing pair, choose theta between the two angles. Both contact boundaries of the intervening coarsened band point INTO it or are neutral. It must have an outgoing diameter arc, supplied by a lower or exceptional terminal. For a nonincreasing pair the band similarly needs an incoming diameter arc, supplied by an upper or exceptional terminal. At an extreme band use theta equal to its only boundary angle; it must have both incoming and outgoing diameter arcs. Thus any extreme band with no exceptional terminal contains both a lower and upper terminal.

Write N_-,N_+ for the number of distinct nonexceptional lower/upper terminals in the entire original core. Disjointness of coarsened bands and the B exceptional budget imply

    a+2 <= N_-+B,     d+2 <= N_++B.

For a weakly increasing subsequence of s angles, a=s-1, giving s+1<=N_-+B; for a weakly decreasing subsequence s+1<=N_++B. This holds for EVERY subsequence, not just neighboring cuts, and can be used on the nested subfamily of a near-parallel adjacency-tree path. Ties are handled at exact perpendicular directions, where no contact arc remains.

A stronger incidence statement in the stable-orientation case: if all diameter arcs have fixed orientations throughout the selected angular range and there are k distinct directed nonloop diameter arcs in the coarsened graph, then k>=max(a+2,d+2). Each designated band requires its own outgoing/incoming arc (distinct tail/head, respectively). In particular a monotone selected family has k>=s+1. If no neutral original diameter pair occurs at any selected boundary event, then k is at most the number of original diameter pairs. Without stability, the terminal inequalities above remain valid, but one must not count the union of all changing directed rows as distinct original pairs.

## 2. The monotone directed-row bound is sharp in the graph abstraction

For b labels 0,...,b-1 and strictly increasing cut angles, take Q consisting of 0->b-1, b-1->0, and i->b-1 for 1<=i<b-1. This is a stable antitone relation of exactly b arcs (including b=2). At event theta=phi_j the left contact chain points right from 0 to j, and the right contact chain points left from b-1 to j+1. Every vertex can be reached from the extreme reciprocal SCC, and every vertex returns directly to b-1 (or is itself extreme). All event graphs are strongly connected; intervening angles add a contact arc to one such graph. Reversing all arcs and the angular order gives the decreasing case.

This complements NARROW-QUOTIENT-SHARP.md: unrestricted distinct rank orders can require only about half as many directed diameter arcs as bands, while monotone rank order forces one per band. Neither abstract construction is asserted geometrically realizable.

## 3. What would be sufficient for a geometric advance

If an actual large family is shown to possess a long monotone angular subsequence with too few original lower (or upper) terminal incidences on the relevant side, the first inequality gives a genuine failing directional cut certificate. In particular exceptional-free one-sided internal bands impose the appropriate strict ordering, not arbitrary rank order; the opposite sign must occur at any forbidden step. The current global terminal counts are still linear in D, so a linear family alone does not yield a contradiction. The actual ordering and incidence bounds must be strengthened or a different fixed-cardinality exchange found. No unrestricted exact unit triangle, native kernel verification, or independent mathematical review is claimed.
