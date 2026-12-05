# Every independent family of at most twenty-five five-sets peels

Over any finite ground, a binary-independent family of at most 25 physical five-set boundary columns has an integral triangular minor. Equivalently, a nonempty closed family of that size, with every occupied four-set in at least two members, has a binary dependence. Repeatedly removing the column and an actual uniquely occupied row lifts a triangular minor. The ground bound in this result is uniform.

Consider a smallest nonempty closed independent family F of size N≤25. Each nonempty vertex link is a closed tetrahedron family. If its size is ≤7, ClosedUniformLayers (4k−4 at k=4) implies it contains a binary cycle. That cycle must be a five-tetrahedron simplex boundary by the support gap. Each tetrahedron outside this link simplex has at least three triangles outside it, at most one of which can be shared with the one other available extra tetrahedron. It has a free triangle. Thus a closed link of size ≤7 consists of the simplex boundary alone. Its opposite five-set σ cannot belong to F, or σ and the five cones would be dependent. Replace the cones over the boundary by σ. Every external ridge retains its incidence multiplicity, the interior cone ridges disappear, and any dependence in the smaller family lifts by replacing σ with the sum of the removed cones. This contradicts minimality. All ground points therefore meet at least eight five-sets. The total five-set/vertex count bounds the used ground size v by floor(5N/8)≤15. On at most six vertices any closed nonempty five-set family is the full simplex boundary, hence dependent.

Fix a least-degree vertex a on each possible ground with 7≤v≤15. Its tetrahedral link L is closed and has |L|≤floor(125/v). The checker enumerates every such link up to permutations. For one triangle-connected component start with one tetrahedron. Whenever a triangle is singly occupied, choose it and look at every possible new coface. At a closed state also try every adjacent tetrahedron, since the connected component of the desired final link can grow further. In a connected continuation the next attached top introduces at most one fresh vertex, named in first-use order. Canonical keys permute the vertices within cells refined by occurrence and pair-incidence data. The only permutations omitted exchange vertices whose literal swap preserves the current family. Both steps preserve all isotypes. Disconnected links are formed by unions of closed connected components: the program tries every injective identification of component vertices with ground labels and requires disjoint sets of occupied triangle rows across components. There are at most floor(|L|/5) components.

The remaining five-sets H avoid a, on v−1 points. The tetrahedral rows of L have initial degree one from their apex caps. Choose one still-singleton row deterministically; a closed continuation must use one of its remaining five-set cofaces. The program tries each one and excludes earlier siblings for later trials. The fresh-label option comes last, so renaming unused labels preserves this exhaustive search. A collection of mutually incompatible requested rows (each pair with union larger than a five-set) needs at least that many additional cells. Binary independence is maintained by exact XOR elimination of the physical five-set columns restricted to the rows outside L. A dependence of this projection means a nonempty off-apex sum has boundary supported in L. Coning its boundary at a extends it to a full binary dependence, because that boundary is already a cycle. The converse follows by restriction. Thus every discarded dependent branch is genuinely ineligible.

Source 4d94e9c4b7ccb9d297a442fa73fe5a4bd0180bc0:five_set_all_grounds.cjs. Run with Node arguments 25 4000000. The cases with v≤10 additionally enumerate the simple minimum link already eliminated on paper. From v=7 through 15 the numbers of link representatives and visited carrier states were:

| Vertices | Links | Visits |
|---:|---:|---:|
| 7 | 10 | 34 |
| 8 | 47 | 7133 |
| 9 | 23 | 271794 |
| 10 | 15 | 1297458 |
| 11 | 9 | 1583799 |
| 12 | 7 | 2711382 |
| 13 | 3 | 632247 |
| 14 | 1 | 419809 |
| 15 | 1 | 419840 |

Across 116 minimum links and 7,343,496 visited states there were zero cutoffs and zero independent closed terminals. Counts are visits in this finite exhaustive search, not counts of unlabeled original complexes. The argument requires no global acyclicity hypothesis to obtain the binary-independent-family conclusion.
