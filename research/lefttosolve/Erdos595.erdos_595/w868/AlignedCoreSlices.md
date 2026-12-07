# Exact aligned-core slice reduction and saturated-intersection threshold

Written supporting theorem, 2026-12-07. This is not the registered Erdős 595 solution. It extends the aligned-overlap argument in three-local-age-obstruction.md and the special single-exchange decomposition, without assuming any relational age, group law, translation invariance or realizability of all tuples. No Lean verification is claimed.

## 1. Arbitrary support graphs: exact reduction

Fix an infinite palette cardinal λ and a finite r≥3. A simple graph G has vertices assigned tags t from a set T of size at most 2^λ. For each tag t fix an index set I_t of size at most λ. Each vertex v of that tag has an injective coordinate map v:I_t→X. Require that (tag, coordinate map) identifies the vertex uniquely. The domain may be an arbitrary subfamily of these tuples. No adjacency invariance is assumed in this section.

For same-tag vertices u,v define their overlap relation R(u,v)={(i,j):u(i)=v(j)}. Call it aligned if it is diagonal, and then put D(u,v)={i:u(i)=v(i)}. For each t suppose the set of D(u,v) that actually occur on aligned adjacent pairs has size at most λ. This holds automatically for finite supports, with no restriction on X or the domain. Crucially, no bound on the number of NON-aligned overlap relations is needed.

For a tag t, an occurring D⊆I_t, and an injective assignment a:D→X, define the core slice H(t,D,a). Its vertices are the domain vertices of tag t with restriction a, and its edges are precisely the G-edges with overlap relation equal to {(i,i):i∈D}. Equivalently, after fixing a, these edges have pairwise disjoint petals (the coordinates outside D). Any pair of disjoint petals in this domain has exactly the indicated overlap since each tuple is injective.

**Theorem.** G has a λ-indexed K_r-free edge cover if and only if every core slice does.

Forward is restriction. For the reverse, use a single λ-sized disjoint union of three palettes:

* Cross-tag edges: inject T into {0,1}^λ and colour an edge between unequal tags by a coordinate where their binary names differ, for example the least. Each such layer is bipartite.
* Same-tag nonaligned edges: well-order all vertices, write u<v, and choose any i≠j with u(i)=v(j). Give the edge the code (i,j) in λ×λ, after fixing an injection I_t→λ for each t. These layers are triangle-free. Indeed a monochromatic triangle u<v<w necessarily has one tag; the three equalities u(i)=v(j), u(i)=w(j), v(i)=w(j) force v(i)=v(j), contradicting injectivity. The proof only uses the chosen witness to nonalignment, not the full overlap.
* Same-tag aligned edges: fix, independently for each t, an injection from its occurring D's into λ, and independently choose a K_r-free λ-colouring for every H(t,D,a). Colour uv by the code for D(u,v) together with its colour in the slice with a=u|D=v|D. There are at most λ² colours, even across all tags and all actual cores; no core itself is encoded.

A monochromatic r-clique in the last palette must lie in one tag. Injectivity of the D code makes every pair have the same D. All r vertices then agree on D, so all edges belong to one actual slice, with its one chosen colouring, contradicting its K_r-free property. The two other palettes have no monochromatic triangle and hence no monochromatic K_r. This proves the equivalence.

Thus any finite-support graph defeating countable triangle-free covers must already fail on a single exact-core disjoint-petal graph (without needing any Cayley cancellation or a common choice of all slice covers). For countable supports the same conclusion holds if the aligned patterns that actually appear on edges are countable per tag. Arbitrarily complex nonaligned patterns do not obstruct this reduction.

## 2. Saturated aligned intersections: a sharp cardinal criterion

Retain the hypotheses above. Say that an aligned slice is saturated if, whenever it contains an edge, every pair of distinct vertices of the slice whose petals are disjoint is an edge. Assume this for every slice. There is still NO restriction on cross-tag or nonaligned edges. This includes adjacency rules on aligned pairs depending on the tag, the shared positions, and the actual ordered core values, without depending on the two petals. Domain restrictions are arbitrary.

**Theorem.** The following are equivalent, for every fixed finite r≥3:

(i) G has no clique of cardinality (2^λ)^+;
(ii) G has a λ-indexed triangle-free edge cover;
(iii) G has a λ-indexed K_r-free edge cover.

Proof. Assume (i). Fix a nonempty-edge slice. Its petal is nonempty (otherwise there is at most one vertex). By the maximal principle choose a maximal family M of vertices with pairwise disjoint petals. Saturation makes M a clique in G, so |M|≤2^λ. Every vertex's petal meets the union U of the petals of M, by maximality. Each petal has size at most λ, so |U|≤2^λ. Assign each vertex one point in that intersection. Adjacent vertices in the slice have disjoint petals and hence different chosen points. This is a proper vertex colouring of the slice by at most 2^λ colours. Name those points by binary functions on λ; colouring an edge by a position where the names differ gives λ bipartite layers. Edgeless slices need no layers. Apply section 1 with r=3 to get (ii). Implication (ii)→(iii) is immediate. If (i) fails, restrict the colouring from (iii) to a clique of size (2^λ)^+. The classical Erdős–Rado partition theorem (2^λ)^+→(λ^+)²_λ yields a monochromatic clique of size λ^+, in particular a K_r, contradiction. A cover can always be converted to a colouring by assigning each edge one covering index. This proves all directions. Reference: Erdős and Rado, A partition calculus in set theory (1956), https://www.renyi.hu/~p_erdos/1956-02.pdf.

Consequently, on this broad class the whole infinite edge-palette problem collapses to the large-clique threshold. In particular a K4-free graph with countable tags and finite supports cannot be a witness if its aligned core slices are saturated. The obstruction persists for supports of countable size with countably many actually occurring aligned patterns. It is a restricted-family theorem, consistent with the positive relative-consistency result. It does not assert that arbitrary K4-free graphs are coverable: already singleton supports with arbitrary nonsaturated adjacency encode any graph.

## 3. Uniform finite bound (stronger than countable coverability)

For finitely many tags, say m≥1, with |I_t|≤k<ω, assume saturation and G is K_s-free for finite s≥3. There is an explicit finite bound for triangle-free layers:
ceil(log₂ m) + k(k−1) + Σ_{D⊊[k]} ceil(log₂((s−1)(k−|D|))).
Here [k]={0,...,k−1}, the sum is zero for k=0, and log terms in the sum always have positive arguments.

Indeed the cross-tag palette needs ceil(log₂ m) bits, and the off-diagonal witness palette needs k(k−1) colours. Identify I_t with an initial segment of [k]. For an aligned slice, maximal disjoint family M has at most s−1 members since it is a clique. Hence |U|≤(s−1)(|I_t|−|D|)≤(s−1)(k−|D|). Use binary names of that bit length (more precisely the ceiling of the log) for the proper vertex colours and then the corresponding bipartite edge cuts. All slices with the same D code may reuse the same finite palette: a monochromatic triangle has one tag, one D and one actual core. The case of empty petals has no edges. This proves the displayed bound, even if the graph has arbitrary cardinality. For s=4 this prevents a finite-palette gap, not merely the countable-palette gap, for uniformly bounded saturated finite-support constructions.

## 4. Research consequence

A search using variable finite support length, arbitrary index-dependent core predicates, or additional arbitrary nonaligned edges cannot circumvent the previous finite-tuple obstructions merely by abandoning the homogeneous parameter structure. For a root witness the exact-core slice reduction requires a genuine nonsaturated disjoint-petal adjacency obstruction; on a fixed aligned slice, unrestricted matching/clique counting is no longer sufficient. The relevant target is a coupling of disjoint petals in at least one such slice with enough missing edges to avoid K4, yet no countable triangle-free edge decomposition. This is an exact search localization, not an unconditional construction. The supporting results are written mathematics only; the canonical pin has not checked them and no upstream filing is authorized.
