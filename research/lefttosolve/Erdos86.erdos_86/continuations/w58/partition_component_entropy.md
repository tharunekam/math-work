# Retained components and irreducible factors of admissible cube partitions

Let \(H\subseteq Q_n\) have only empty, opposite-two and three-edge squares. Its missing-edge components are coordinate subcubes called tiles. Two tiles have **separation** equal to the number of coordinates on which both are fixed to opposite bits. Distinct tiles have positive separation different from two. The *contact graph* has one vertex per tile and an edge between tiles of separation one.

Every connected component of the **retained** graph is also a coordinate subcube. All of these subcubes are parallel and carry identical connected graphs. This forces an exact limitation on attempts to build dense examples by substituting partitions into larger tiles. If every irreducible factor of such a substitution has maximum codimension at most \(k\), then
\[
 \mathbb E_x (k+1)^{\deg_H(x)/k}\le n+1,\qquad
 \mathbb E_x\deg_H(x)\le\frac{k}{\log_2(k+1)}\log_2(n+1).
\]
The bound allows different substitutions in different tiles and reuse of physical coordinates. The \(3h\)-regular family on \(4(4^h-1)/3\) axes attains the asymptotic coefficient \(3/2\) when \(k=3\). Superlogarithmic growth under the square-pattern restriction would require irreducible factors of unbounded local codimension.

## Retained components

Suppose a retained component \(C\) contains an \(i\)-edge. Over its projection that \(i\)-fiber is full in \(C\). Follow any retained edge in a different direction \(j\) from a full fiber to a neighboring fiber. If the latter contained only the reached point, its \(i\)-edge and the opposite \(j\)-edge would both be absent, since their other endpoint is outside \(C\). The square would then contain just the retained \(j\)-edge or that edge together with the adjacent \(i\)-edge. Both possibilities are excluded. Connectivity therefore propagates fullness over all the \(i\)-fibers met by \(C\).

Let \(S\) be the set of directions in which \(C\) contains an edge. The component is closed under every flip in \(S\) and has every coordinate outside \(S\) fixed. At \(x\in C\), every external direction is missing, so all of those directions are free in the missing tile through \(x\). The entire flag vector of retained directions is constant under changes of these external coordinates. The graph on every parallel \(S\)-subcube is consequently the same connected copy. This also covers a component consisting of a single point, in which case the whole retained graph is empty.

In particular two edge-disjoint admissible graphs on the same cube have disjoint sets of active directions. Each retained component of the first lies in a single missing tile of the second. That tile is free on all the first graph's active coordinates, and the retained components cover all vertices. A quantitative version counts the missing tiles of the second graph that meet an active component \(C\) of the first. If there are \(t_C\) such tiles, at least \(t_C-1\) edges of \(C\) are retained in both graphs, by connectedness of the graph obtained by contracting the tile labels. Summing over \(C\) gives a physical overlap lower bound.

## Geometric factors and contact cliques

A partition is irreducible if no proper collection of two or more tiles has a coordinate subcube for its union. For this established terminology and the closure test used in the replay, see Filmus, Hirsch, Kurz, Ihringer, Riazanov, Smal, and Vinyals, *Irreducible Subcube Partitions*. [Article](https://doi.org/10.37236/11862)

Suppose a proper collection of tiles fills the coordinate subcube \(U\). Coarsening this collection to \(U\) preserves admissibility. For an external tile \(T\), the minimum separation of a child of \(U\) from \(T\) equals the separation of \(U\) from \(T\): choose a closest pair with one point in \(U\), and take the child containing that point. Separation two in the coarsened partition would have been witnessed before coarsening.

Moreover \(T\) contacts either all the children of \(U\) or none. Only the case where \(T\) has separation one from \(U\) needs proof. Within \(U\), fix the free coordinates on which \(T\) prescribes values. This gives a subcube \(V\) consisting of the points in \(U\) closest to \(T\). No edge retained by the inner partition can go from \(V\) to its complement. At the endpoint outside \(V\), its tile would fix the traversed coordinate in addition to the original conflict between \(U\) and \(T\). All its other shared literals agree with \(T\), giving exactly two conflicts. Thus \(V\) is a union of retained components within \(U\). They are parallel flats on the active inner axes, by the preceding result. Every child tile is free on the inactive inner axes, so each meets \(V\) and contacts \(T\).

Consequently in the contact graph the children of \(U\) form a *module*, meaning that every external vertex has the same adjacency to all of them. In particular a clique in the coarsened contact graph can expand any one of its vertices into any clique of the corresponding inner contact graph. Factoring repeatedly into irreducible partitions terminates by strict decrease of the tile counts at each nontrivial split. The inequalities below hold for each such decomposition; uniqueness of the decomposition is unnecessary.

Every contact clique has at most \(n+1\) vertices. On a clique of size \(q\), coordinate \(i\) contributes the complete bipartite graph between tile literals \(0\) and \(1\). Each pair of tiles is covered exactly once, since its separation is one. For completeness, if \(q>n+1\), choose a nonzero real vector \(u\) with sum zero on the clique and sum zero on each of the \(n\) zero-literal shores. Summing \(u_su_t\) over distinct unordered pairs then gives zero by the biclique partition but also equals \(-\|u\|_2^2/2\). This is the elementary Graham–Pollak bound.

## The multiplicative bound along a factorization

At a vertex of an admissible graph, the root tile and the tiles at all retained neighbors form a clique. Indeed two distinct retained directions at the root force exactly one of the opposite edges of their square to be present. Its endpoints then show contact between the two neighbor tiles. These neighbor tiles are distinct, since a tile containing both opposite corners would contain the root. A tile of codimension \(d\) therefore participates in the clique of a uniform root with probability exactly \((d+1)2^{-d}\): the tile has mass \(2^{-d}\) and its \(d\) disjoint neighbors obtained by single flips in its fixed coordinates have the same mass.

Independently sample this clique in every local factor. Starting at the outermost one, expand each selected tile by its sampled inner clique. Every resulting leaf set is a clique by the module property. For a leaf \(L\), let \(d_1,\dots,d_h\) be its codimensions within the successive inherited tiles. Its mass in the original cube is \(p_L=\prod_t2^{-d_t}\). Its probability of membership in the expanded clique is \(p_L\prod_t(1+d_t)\). Its actual degree equals \(\sum_t d_t\). Summing the membership probabilities proves the exact estimate
\[
 \mathbb E_x\,\prod_t\bigl(1+d_t(x)\bigr)\le n+1.
\]
For \(0\le d_t\le k\), concavity of the logarithm gives \(\log_2(1+d_t)\ge d_t\log_2(1+k)/k\), proving the two bounds above. In particular, regardless of the largest factor, the mean number of retained directions contributed at steps of codimension at most \(k\) is at most \(k\log_2(n+1)/\log_2(k+1)\).

## Finite checks

The companion Node program reconstructs the whole seven-cube isometry census from the five-cube exact cover and six-cube facet gluing. It prescribes a largest six-cube facet, exhausts its completions, and canonicalizes the resulting partitions under translations and coordinate permutations as in ninth_cube_partition_census.md. It includes the whole cube separately, and checks the orbit sum against the full labelled count. Of **3,751 isometry classes**, exactly **ten** are irreducible and use all seven directions. Their retained edge counts are 189, 203, 204, 209, 213, 216, 216, 220, 240 and 280.

The replay checks the actual retained components, every proper subcube union, the adjacency to each external tile and the multiplicative bound for a recursive factorization in every labelled graph through dimension five and every seven-cube orbit. It additionally locates irreducible factors by expanding the smallest containing subcube of each pair of tiles until the collection closes. This structural bound and the lower constructions in ninth_cube_partition_census.md leave the optimal unrestricted-factor growth rate open.

## Sharp coefficient when all factors use at most seven axes

The coefficient \(3/2\) in the mean-degree bound holds more generally for **every** partition whose irreducible factors each use at most seven active directions. An individual factor may have tiles of codimension up to seven. The regular examples still show that this coefficient cannot be decreased for the whole class.

For a local factor with tile masses \(p_i=2^{-d_i}\), let \(q_i\) be tile \(i\)'s inclusion probability under any chosen distribution on local contact cliques. The global construction still produces a clique, so, with independent choices at every node and a uniform original point,
\[
 \log_2(n+1)\ge
 \mathbb E_x\sum_{t\ \mathrm{on}\ x}\log_2(q_t/p_t).
\]
This follows by Jensen from \(\mathbb E_x\prod_t(q_t/p_t)\le n+1\). It suffices that each local distribution satisfies \(\sum_i p_i\log_2 q_i\ge-\tfrac13\sum_i p_i d_i\). The summands can then be averaged first within their local factors and then over all ancestors.

The exhaustive seven-cube census gives 26 irreducible isometry classes including padding by inactive axes and the constant partition. For each, enumerate all maximal cliques of its contact graph. The uniform law on those cliques works in 25 classes. For the remaining class assign weight \(2^{4|C|}\) to a maximal clique \(C\). To certify the logarithmic inequality entirely with integers, let \(L\) be the sum of clique weights, let \(A_i\) be the sum over cliques containing tile \(i\), and put \(v_i=128p_i\). The replay checks
\[
  2^{\sum_i v_i d_i}\prod_i A_i^{3v_i}\ \ge\ L^{384}.
\]
All factors on at most seven active axes occur in this list after padding. This proof covers substitutions in any dimension and at any depth.

## The full eight-axis irreducible census

The logarithmic bound with coefficient \(3/2\) above holds if every irreducible factor uses at most **eight** active axes. There are exactly twelve irreducible isometry classes with eight active axes. Their edge counts are 381, 402, 408, 411, 425, 429, 430, 436, 436, 445, 462 and 480. Each satisfies the strict factor inequality using the uniform distribution on its maximal contact cliques.

Here is the completeness argument for the additional enumeration. Normalize an eight-cube partition by making a largest seven-facet its lower facet, and range over all 3,751 lower-facet classes from the preceding calculation. The trivial lower facet cannot be a largest facet of an everywhere-active partition. A tight partition has a connected retained graph, so it has at least \(2^8-1=255\) edges. The seven-facet upper bound is 280. A tight irreducible candidate has no identical lower/upper nonspanning tile: the two tiles would unite to form a proper flat. Nor may the upper facet consist of just one tile. A spanning full-facet tile is the trivial partition, and a nonspanning full-facet tile leaves a proper lower-facet union unless the partition has just two tiles, using one active axis. Consequently every upper-facet vertex has horizontal tile codimension at least one.

Enumerate upper tiles at the first uncovered point. A new nonspanning tile must turn every lower tile at literal distance one into a spanning tile: otherwise those two full-dimensional tiles oppose in exactly two coordinates. All forced tiles must be disjoint from the proposed upper tile and compatible with all chosen upper tiles. Distances zero and two within an upper facet are forbidden between distinct tiles. The reverse incidence lists anticipate which nonspanning choices would force an already prohibited spanning tile. At any node let \(b\) be the lower-facet edge count, \(r\) the number of unassigned upper vertices, and \(s\) the running contribution to twice the edge count beyond \(b\) from assigned vertices. Let \(t\) be the number of assigned vertices in spanning tiles. The assigned horizontal upper-edge contribution is \(s/2-(128-r-t)\); completing the residual upper tiles contributes at least \(r/2\) more horizontal edges. The lower facet is largest, so prune if the resulting lower bound on the upper-facet size exceeds \(b\). Each physical edge belongs to seven of sixteen seven-facets, hence prune also when \(7(b+s/2+r/2)>16b\). Upper bounds from the unassigned vertices and the maximum seven-facet edge count discard branches that cannot reach 255 edges.

For each emitted partition, close every pair of tiles under the operation of adjoining all tiles met by their affine coordinate hull, rejecting proper closed unions. Check active axes and all physical square types before deduplicating via cube isometries. The JSON includes a canonical encoded representative, its stabilizer, actual edge and square counts, and its clique certificate for each orbit. A canonical tile integer is its axis mask times 256 plus its fixed literal values. In the exact clique test the denominator exponent is now \(3\cdot256\). No assumption on irreducible factors of larger dimension is used.

## Stability of the sharp coefficient

In the same finite class let \(D_*\) be the expected sum of the local tile codimensions along the factorization at a uniform vertex, counting only factors other than the tight four-cube partition into eight one-dimensional tiles. Write \(D\) for the full mean retained degree. Then
\[
 \log_2(n+1)\ \ge\ \tfrac23 D+\tfrac1{245}D_*.
\]
For every strict finite certificate, the code verifies the stronger integer comparison
\[
 \bigl(2^{\sum v_i d_i}\prod_i A_i^{3v_i}\bigr)^{245}
 \ \ge\ \bigl(L^{3\cdot2^s}\bigr)^{245}\,2^{3\sum v_i d_i},
\]
where \(s\) is the dimension used for the replay. Among all 38 padded and tight factors the only equalities in the original bound are the trivial partition and the regular four-cube orbit. The trivial partition contributes zero to \(D_*\). Thus if \(D\ge(3/2-o(1))\log_2(n+1)\), the total expected degree contributed by every other type together is \(o(\log n)\). This is a statement about the actual factorization, with arbitrary coordinate reuse and arbitrary choices of geometric factors.
