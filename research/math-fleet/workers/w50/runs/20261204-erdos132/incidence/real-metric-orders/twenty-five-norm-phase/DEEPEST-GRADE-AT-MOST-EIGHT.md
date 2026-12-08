# The deepest scale in a stable F25 chart has at most eight hues under one rarity

Suppose n≥5 distinct planar sites admit the normalized stable F25 setup with residue conjugation equal to Frobenius, and suppose that exactly one positive Euclidean distance occurs at most n times. At the globally deepest valuation of a nonzero site difference, partition the sites involved into their parent groups. All distinct sites inside such a parent have different digits at this final scale. Distances at that grade occur only inside those disjoint parents. Write m_i for their sizes, including or ignoring any singletons, so Σm_i≤n. Then this grade contains at most **eight** distinct true distances. There is no restriction on n, on the number of earlier valuation levels, or on the number of parent groups.

The largest physical distance of this grade is rare: its occurrences are diameter edges in the parents attaining it, at most their total size. The global physical diameter is also rare, so uniqueness makes the two the same D. For any one nonzero residue norm there are only six possible displacement vectors from each site within its parent. A bank therefore has at most 3Σm_i≤3n edges and can pay for at most two abundant lengths. There are four banks and only D can be rare. Hence at most nine true lengths occur. If exactly nine occur, every bank contains exactly two abundant lengths; one bank also contains D.

In this nine-colour case the deepest raw mass E=Σ binom(m_i,2) exceeds 8n, since eight abundant hues require at least 8(n+1) edges. Some parent has m_i≥18, as binom(m,2)≤8m up through m=17. No parent has size above 21 by the 22-distinct-digit ten-hue theorem. An 18–21-site parent using nine colours uses the whole common palette, and D must be in its triple norm bank. The natural planar diameter cap m_i is sufficient for the full exact ring/rhombus enumeration, including order 18 at cap 18. For orders 18,19,20,21 the only nine-hue results, up to positive squared-distance scaling, are H∪{19} and H∪{21}, where

    H = {1,3,4,7,9,12,13,16}.

The latter extra arises only at order 18. The ambiguous-code physical survivors use just H. For these two fixed nine-hue palettes no site has three neighbors at square 12, as shown below. Therefore the square-12 graph has degree at most two in every parent and has at most Σm_i≤n edges, giving a second rare hue distinct from D.

It remains that every parent of size at least 18 uses at most eight hues. The unrestricted bound g(7)=16 excludes seven, and the distinct-digit stable eight-hue classification forces a scaling of H. The unrestricted g(8)=19 bounds these parent sizes by 19. Normalize a first such parent to H; all other such parents have the same scale. Indeed two eight-element subsets of a common nine-element set share at least seven values, while two unequal positive scalings of H share at most three, by directly enumerating ratios of elements of H. The whole deepest palette is thus H∪{q} for one unknown positive squared distance q. Square 12 is ordinary because square 16 is present.

## An arbitrary ninth squared distance in real geometry

In a real planar set with squared palette contained in H∪{q}, consider a site with three neighbors at square 12. Let u,v,w be the three chord squares between those neighbors. The radius-√12 circle gives

    12(2uv+2vw+2wu−u²−v²−w²)=uvw.

Three collinear distinct neighbors cannot belong to this circle. No triple drawn entirely from H satisfies the equation. The complete algebraic candidates for q are as follows.

* If the three chords are q, then q=36.
* If two are q and the other is u in H, then q²−48q+12u=0.
* If one is q and the others are u,v in H, then 12q²+(uv−24u−24v)q+12(u−v)²=0.

Keep both positive quadratic roots without identifying duplicates. There are 81 candidates counted this way. Neither 19 nor 21 occurs. To check the resulting configurations, put the pinned center and its first neighbor at (0,0),(24,0) after multiplying ordinary coordinates by 2√12. A further point at squared distances a,b from the anchors has scaled coordinates X=12+a−b, Y=±√(48a−X²). Enumerate all assignments from H∪{q}. Retain two further neighbors of the center at square 12 only when mutually compatible, then enumerate every mutually compatible set of additional pins. Every true realization gives a clique. Interval arithmetic is outward at 112 fractional bits with integer square roots; possible additional edges are always retained. A possible square-12 edge is counted in favor of the candidate.

The 81 root instances give 413 four-site anchors and 1,175 anchored clique visits. Their maximum size is eleven. For every such clique the exact upper computation gives

    binom(m,2) + 2 f₁₂ − 10m ≤ −24,

where f₁₂ counts square-12 edges. This is a finite physical result independent of residue fields or valuations. For an H-only parent of size at least 18, a separate two-anchor run (anchoring on a square-12 edge, with the zero-frequency case immediate) gives f₁₂≤9 at both sizes 18,19.

## Summing the physical budgets

For a parent of size m≤17 with no three-neighbor pin, f₁₂≤m and binom(m,2)≤8m, giving binom(m,2)+2f₁₂≤10m. If it has such a pin, the stronger finite inequality just proved applies. For m=18 or 19 the common-palette argument already forced H, and binom(m,2)+2·9≤10m at both sizes. Thus

    E + 2 Σ f₁₂ ≤ 10 Σ m_i ≤ 10n.

Eight abundant lengths would give E≥8(n+1)+1 and Σ f₁₂≥n+1, a contradiction. This excludes the nine-hue deepest scale in all cases.

Replays: `node unknown-ninth-hue-square-twelve-pins.mjs` and `node few-diameters-nine-colour-palettes.mjs`. The former JSON retains every interval, clique maximum and half-edge count. The latter includes all admissible natural diameter counts through 21 sites. The distinct-digit structural dependencies are EIGHT-DISTANCE-CLASSIFICATION.md (allowing physical equilateral triangles), TWENTY-TWO-DIGITS-TEN.md, FEW-DIAMETERS-NINE-COLOUR-PALETTES.md and their referenced ring and tangent eliminations. This is a necessary condition for a stable one-rare counterexample, with eight or fewer terminal hues remaining.
