# Extreme sites and the first two onion layers

Let A be a finite planar configuration and d>0 a realized distance with at most one strictly larger realized distance. Put N(x)={y∈A : |x−y|=d}. A site is extreme when it lies outside the convex hull of A with that site erased. Let T be any subset of A containing both endpoints of every d-edge. Then
```
pairMultiplicity(A,d) ≤ |T| + #{x∈T : x is extreme in A and |N(x)|≥2}.
```

For the diameter-only case, all d-edges occur in T and the existing diameter bound on T is |T|. For a genuinely second-largest distance, every inner site has at most two neighbors that are themselves incident to other d-edges. Each extreme site has at most four such neighbors. To see the latter without any minimum-degree requirement, consider five putative nonleaf neighbors of u. Retain u and the selected sites temporarily to order five rays about u. Extremity of u persists by convex hull monotonicity. Apply the five-fan middle-leaf obstruction in the original configuration. Its middle neighbor is incident only to u, a contradiction.

For a direct count, take H={x∈T : |N(x)|≥2}, U the extreme sites of H, C=H∖U and L=T∖H. The directed d-edges between two members of H are bounded by 2|C|+4|U| using their initial vertex. The number of directed edges from L is at most |L|. Every remaining directed edge ends in L and is the reverse of one of these. Thus the full directed count is at most 2|C|+4|U|+2|L|=2(|T|+|U|). Extremity throughout is measured in A; no reconstruction of the convex hull of T is needed.

Let P be the set left after two upstream convex-peeling steps: each step erases the extreme vertices and retains all other sites. Then T=A∖P contains every endpoint of every top-two length by the upstream rank/localization lemma. For either of these lengths, multiplicity exceeding |A| forces more extreme sites of d-degree at least two than there are sites in P. In particular, when |P|≥|extreme(A)|, both longest lengths are rare, provided at least two lengths are realized. The canonical upstream counting inequality supplies two distinct lengths whenever |A|≥5.

The layer-count hypothesis can hold when the existing 3|T|≤2|A| estimate fails. For example, take three nested convex polygons whose vertex counts are 3, 12 and 4, each strictly inside its predecessor. The first two layers have 15 of the 19 sites, and the deep interior has four sites against three extremes. The comparison concerns the two layer conditions; this example makes no assertion about having few distinct distances.

The modules are WeightedNeighbors.lean, ExtremeLayerSupport.lean and ExtremeLayerDeep.lean. They are independent root research under the existing W50 claim. The overlapping canonical second-distance filing remains held separately.

## Refined excess at actual branching sites

Let q_j count sites x of the d-edge support with at least j neighbors y whose d-degree in the original configuration is at least two. Every site counted by q₃ or q₄ is an original extreme. The high-degree subgraph has at most 2|H|+q₃+q₄ arcs, since its local degrees are at most four. The arcs outside it contribute at most 2|T\\H| after orienting the leaf incidences. Thus 2 μ_A(d) ≤ 2|T| + q₃ + q₄. A configuration with at least five sites and at most one rare distance has a popular second-largest d satisfying 2|deep(A)|+2 ≤ q₃+q₄. The two classes are nested and only vertices counted twice need four distinct high-degree neighbors. The candidates in WeightedNeighborDegrees.lean and ExtremeLayerBranching.lean formalize these precise hypotheses.
