# The first boundary value in the complete-lower-layer problem

This is a mathematical derivation for the registered H2 hypotheses, independent of a pending Lean formalization. Let p be the target ridge size and k=m−p≥2. Fix an inclusion-maximal integral-acyclic extension, suppose its lower (p−1)-layer is complete, and let M be a nonempty stopping subfamily of missing p-ridges. Suppose |M|=3k. The canonical local incidence count supplies a (p+1)-face T with odd M-incidence. The refined tally forces precisely three marked facets. Write A={a,b,c} for their omitted vertices in T, F=T∖A, and W=V∖T, of size h=k−1.

For w∈W, encode the p-faces having w as their only exterior vertex as a graph E_w on T. An edge xy records (T∖{x,y})∪{w}∈M. Every marked vertex of A has positive degree. Every incident vertex outside A has degree at least two: the stopping condition applied at that unmarked facet gives a second incident edge. Thus |E_w|≥2. When |E_w|=2, both edges are among the three pairs of A, by the canonical parents-selected lemma. None of these three pairs can occur in every E_w. Its complementary (p−1)-face has both in-T enlargements in M, so an edge common to every E_w would give a full star of missing ridges, ruled out by the integral filling.

Let P contain unordered pairs of distinct exterior vertices that occur together in some face of M with exactly those two exterior vertices. If E_v≠E_w then {v,w}∈P. More precisely, for each edge xy of their symmetric difference there must be a face (T∖D)∪{v,w}∈M with {x,y}⊆D and |D|=3. To see this, apply stopping at w to (T∖{x,y})∪{v}. The neighbor contains w. It must retain v, since the same edge is absent at w. The rest is a subset of T∖{x,y}. Use v and w in the opposite order for the other direction.

The physical decomposition into exterior cohorts gives

`3 + sum_w |E_w| + |P| ≤ |M| = 3h+3.`

Equality in this tally rules out all members with at least three exterior vertices and gives precisely one actual two-exterior face for every pair in P.

## All exterior labels are equal

Their common size is at least three, since two edges among the three pairs of A would give full stars. Thus they all have size three, P is empty and the tally is exact. The common graph has no internal pair of A. Three edges cover all three vertices of A, hence each edge joins its own marked vertex to an unmarked endpoint. Positive unmarked degrees are at least two, so all the unmarked endpoints are one and the same vertex x. The common graph is the three-edge star centered at x.

Consequently M consists exactly of F'∪{i,j,u} where F'=T∖(A∪{x}), {i,j} is a two-element subset of A, and u∈{x}∪W. The symmetric difference of the full p-stars at F'∪{a,b} and F'∪{a,c} is nonempty and contained in M. At any (p+1)-face the number of its facets in a full p-star is zero or two. Their symmetric difference likewise has even incidence everywhere. This contradicts the odd-coface property of every nonempty subfamily of missing ridges. If T has no vertex outside A, the common graph was already impossible.

## Distinct exterior labels, with a label of size at least three

Let P₀ be the set of unlike pairs. The canonical two-label count gives |P₀|≥h−1. Since every label costs at least two and at least one label costs three, the tally is exact. There is a unique label of size three at one vertex w. Three distinct labels would give |P₀|≥h and overspend, so all remaining vertices have one common size-two label. It comprises two pairs among A. Neither pair can belong to E_w, as that would give a full star. Choose any other vertex v. There is exactly one (v,w)-face. Its omitted triple D must contain both small-label edges, hence D=A. All three exceptional edges also have to lie in D, as none is shared. But only one of the three pairs of A remains available. This is impossible.

## Distinct exterior labels, all of size two

All labels are two-edge subsets of the three pairs in A. Any two such labels intersect, while no pair is common to all labels. Thus at least three labels occur, so |P₀|≥h and the tally is exact with P=P₀. For an unlike pair, its two differing edges together cover A, so the unique physical face over that pair omits exactly A inside T. Every member of M contains the same (p−2)-face F. The graph-cut obstruction excludes such a nonempty stopping subfamily over a complete lower layer.

These cases exclude |M|=3k. Thus the boundary value 3k, which is included in the hard H2 residual, should also permit completion. At present this argument uses Lean-checked upstream incidence lemmas together with additional written classification arguments. The new numerical claim has no complete strict kernel receipt yet.

[Canonical local-incidence extension](StoppingIncidence.lean) · [Graph-cut obstruction](GraphCore.lean) · [Three-density proofs](ThreeDensityAndGraphCores.md)
