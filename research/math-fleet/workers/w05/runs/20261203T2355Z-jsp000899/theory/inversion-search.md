# Arbitrary circle inversions of triangular-lattice seeds

For the standard 16-site triangular-lattice seven-distance set, every finite inversion image in general position has at least eight distances. The same search establishes the global half bound for all inversions of the complete 19- and 37-site triangular hexagons and of all 18-site one-point deletions of the smaller hexagon. This is a restricted computational result for Erdős 1082(i).

Use coordinates in the basis 1, exp(iπ/3), with squared norm Q(x,y)=x²+xy+y², and put Hᵣ={(a,b)∈Z² : max(|a|,|b|,|a+b|)≤r}. The 16-site seed removes (2,0), (−2,2) and (0,−2) from H₂. The four omitted-site representatives for the 18-site seeds are the center, a nearest neighbor, a corner and an outer-side midpoint. Rotations and reflections of the hexagon give every other single deletion. The source of the 16-site seed describes its seven original distances. [Alon Amit’s report](https://erdosproblemaday.com/report/1082)

At a center o=(x,y) distinct from all sites write R=Q(x,y) and Uⱼ=Q(o−pⱼ). Up to similarity, inversion takes pⱼ to (pⱼ−o)/Uⱼ. Its squared distances are Q(pᵢ−pⱼ)/(UᵢUⱼ). For a fixed pin i, two such distances coincide exactly when the affine profiles Uⱼ/Q(pᵢ−pⱼ) agree. They are linear forms on the lifted vector (1,x,y,R).

A plane containing the three lifted seed points (1,a,b,Q(a,b)) has a unique normal up to scaling. Their affine independence follows when the sites are noncollinear from the first two coordinate projections. For collinear sites the restriction of Q to their line is strictly quadratic, so the three lifts are again affinely independent. The plane equation describes the circle of the three sites, or their common line in the collinear case. The inverted triple is collinear precisely when the center is on that circle or line. This follows because inversion exchanges lines and circles through its center, with lines through the center fixed as sets. Centers on these forbidden planes, including all singular centers, can therefore be discarded.

Let s=floor(n/2)−1. At a fixed pin any s+1 profiles force at least one equality at a putative counterexample. Enumerate all first possible collision normals from that finite list. For each h, choose a pin with s+1 profiles distinct modulo the span of h. One of the resulting differences must supply an independent second normal k. Repeat with span(h,k) to force an independent third normal. Testing for these representatives uses exterior products over the integers. All lower-rank choices were either forbidden or had enough representatives to continue. Each surviving triple of independent normals leaves at most a single affine point (1,x,y,R), necessarily rational in this basis. Test R=Q(x,y), reject all forbidden planes, and count actual squared lengths by rational arithmetic. The rank reduction accounts for arbitrary real centers, including irrational ones. A line inversion or complex conjugation followed by a similarity preserves the pair-distance count as well.

| Seed | n | Budget s | Rank-two spaces | Candidates on Q | General-position candidates | Witnesses |
|---|---:|---:|---:|---:|---:|---:|
| Standard seven-distance seed | 16 | 7 | 357 | 12 | 1 | 0 |
| H₂ | 19 | 8 | 585 | 16 | 0 | 0 |
| H₂ minus center | 18 | 8 | 407 | 1 | 0 | 0 |
| H₂ minus nearest neighbor | 18 | 8 | 585 | 15 | 0 | 0 |
| H₂ minus corner | 18 | 8 | 615 | 19 | 0 | 0 |
| H₂ minus side midpoint | 18 | 8 | 645 | 16 | 0 | 0 |
| H₃ | 37 | 17 | 15,249 | 116 | 6 | 0 |

The candidate counts come from a necessary pinwise collision test. A candidate listed there can exceed the budget. The files invert_triangular.py and invert_triangular.jsonl give the full seed coordinates and stage counts. Run from the repository root with `python research/theory/invert_triangular.py`. The unrestricted planar problem remains open.
