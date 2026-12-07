# Borel tail-invariant graph representation

A second supporting theorem, 2026-12-07, following [TailInvariant.md](TailInvariant.md). The ideal theorem allows a logarithmic number of coordinates but does not guarantee Borel adjacency. Using one coordinate per base vertex per column gives a Borel, dense, meager, null representation with the same clique and palette invariants. Written proof only; the original existence question remains open.

## Statement

Let G be any simple graph on a set V, and set J = (V disjoint union {star}) × N. There exists a graph H on the entire cube 2^J satisfying all of the following simultaneously:

1. G embeds as an induced graph.
2. For every finite r>=3, H is K_r-free iff G is K_r-free; for every set C of colours, H admits a C-indexed K_r-free edge cover iff G does.
3. Its adjacency depends only on the directed sign pattern. It is invariant under changing either or both endpoints arbitrarily in finitely many entire columns, hence in particular under finite-coordinate changes.
4. The ordered adjacency relation in (2^J)^2 is a countable union of locally closed sets (each an intersection of one open and one closed set). It is Borel, meager, and null in the completed independent fair-coin cylinder measure. When G has an edge it is dense and co-dense.

When V is infinite, |J|=|V|, so no increase of infinite coordinate cardinality beyond |V| is needed.

## Construction and proof

For an ordered pair of strings A,B, write s_n(v)=B(v,n)-A(v,n) for its directed comparison in column n, with v ranging over V plus the marker star. Let t_uv be the pattern taking -1 at u, +1 at v and 0 at every other coordinate, where u~_G v is a directed edge.

Declare A~_H B iff there are N in N and a directed base edge u~_G v such that s_n=t_uv for every n>=N. The directed edge must be the same in all those columns. Changing finitely many columns does not affect an eventual assertion; the signs of reversed endpoints correspond to reversing the base edge, and a diagonal pair has every sign zero. Thus H is simple and has the claimed invariance.

Embed v as the string with the singleton token {v} in every column, and zero at the marker. Two such strings have constant directed pattern t_uv in every column, so the embedding is induced.

For a finite clique of H, choose witnesses for every edge, and take one n at least as large as all the finitely many witnessing cutoffs. At that column each edge removes exactly its witnessing base token u and adds its witnessing base token v. The column projection maps to the token graph of G (on all subsets of V) and is injective on this clique. The finite token clique argument in TailInvariant.md gives a base clique of the same size, so H preserves K_r-freeness in both directions. Given a cover of G by K_r-free G_c, apply the construction to each G_c on the same V; every H-edge witnesses a single base edge, so lies in a lifted layer, and the clique argument makes each lifted layer K_r-free. Conversely restrict a cover to the induced copy. The argument includes finite and empty palettes.

## Locally closed pieces

Fix N. The condition E_N that all s_n for n>=N equal s_N, pointwise on V plus star, is closed: it is an arbitrary intersection of clopen finite-coordinate conditions s_n(v)=s_N(v). The condition D_N that at most two coordinates of s_N are nonzero is closed: its complement is the union of cylinders selecting three distinct nonzero coordinates. The condition O_N that there is a directed base edge u~_G v with s_N(u)=-1 and s_N(v)=1 is open: it is a union of two-coordinate cylinders, even for an arbitrarily large graph. On D_N intersect O_N the signs in column N are exactly t_uv. Thus
    Adj(H) = union_(N in N) ( E_N intersect D_N intersect O_N ).
Each piece is locally closed. This is a Borel statement in the full product topology; there is no assertion that O_N is a countable union of cylinders. In particular this does not contradict the F_sigma impossibility in TailInvariant.md.

Every edge agrees at the marker star in all sufficiently late columns. This places adjacency inside the explicit F_sigma meager null set of pairs eventually agreeing along the countable sequence of marker coordinates. The argument that its closed pieces have empty interior and product measure zero is given in TailInvariant.md; hence H has the Baire property and is measurable in the completed cylinder measure regardless of the size of V. Density of adjacency when G has an edge follows by modifying a fixed edge in the finitely many columns mentioned in any nonempty basic cylinder. Density of nonadjacency follows by doing the same starting from a diagonal pair. This concludes all claims.

## Consequence for the root

Erdős 595 has a positive answer exactly when there exists a full binary cube graph that is sign-invariant, invariant under arbitrary changes in finitely many columns, Borel with adjacency a countable union of locally closed pieces, dense, meager, completed-product-null, K4-free, and not countably triangle-coverable. This is an exact normal form obtained by a size-preserving induced embedding of a *hypothetical* witness. It is not an existence proof and no upstream submission is appropriate. In particular a universal negative result for Borel or null sign-pattern rules would already settle the unrestricted problem; the known positive relative consistency makes such a negative approach suspect. The stronger uncountable-change invariance from TailInvariant.md cannot retain Baire measurability, so this column representation also separates the two perturbation regimes.

The next unresolved mathematical obligation is an actual unconditional K4-free graph resisting countable triangle-free covers, rather than a regular representation of one. No compiler replay or external credit is claimed here.
