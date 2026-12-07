# Ultraproducts of free exponent-four graph lifts

The following is a written proof. Lean verification is pending.

Let U be a proper ultrafilter on a set I. For each i, let Vi be a nonempty set and Gi a simple graph on Vi. Put R(V) = (Z/4Z)^(V), the finitely supported direct sum, and write e_v for its basis vector. The free lift L(G) has vertex group R(V) and adjacency
y − x = e_b − e_a for some adjacent base vertices a,b.
The orientation is immaterial because G is undirected.

Let V = ∏Vi/U, let G = ∏Gi/U, and let A = ∏R(Vi)/U. The ultraproduct of the lifted graphs has vertex group A. There is a canonical injective additive map
j : R(V) → A,
sending e_[vi] to [e_vi].

The assignment on basis vectors is well-defined because equivalent representatives agree on a U-large set. It extends uniquely by finite linear combinations. To prove injectivity, take a nonzero finitely supported vector with distinct support germs v1,…,vr. Choose representatives vi(k). Every pair of distinct germs has unequal representatives on a U-large set. Intersect these finitely many sets. On the resulting U-large set the coordinate representatives are pairwise distinct. The value at the representative of any chosen nonzero support coefficient therefore equals that coefficient. Equality of the image to zero on a U-large set would contradict the properness of U.

For x,y in A, adjacency in the ultraproduct of lifts is equivalent to
y − x = j(e_b − e_a) for some edge ab of G.
For the forward implication, choose ordered base endpoints witnessing the lifted edge at every index in its U-large adjacency set. The signs can be absorbed by exchanging the ordered endpoints. Fill the complementary indices using the assumed nonempty vertex sets. Their two germs are adjacent in G and yield the displayed equality. For the reverse implication, intersect the U-large base-adjacency set with the set on which the displayed equality holds.

For any coset C of im(j), choose a_C in C. The map r ↦ a_C+j(r) is a bijection from R(V) onto C. The adjacency formula and injectivity of j show that this bijection preserves adjacency in both directions. Every edge has both endpoints in one coset. Choice therefore identifies the whole ultraproduct of lifts with a disjoint union of copies of L(G).

There is also a graph retraction onto the embedded copy j(L(G)). Choose a representative a_C of each coset C of im(j), and write j⁻¹ for the inverse defined on im(j). Define
h(x) = j⁻¹(x − a_C(x)),
and normalize by h'(x) = h(x) − h(0).
For x = j(r), both x and 0 have the same coset. Additivity inside im(j) gives h'(j(r)) = r. If x,y are adjacent, they have the same coset and h'(y) − h'(x) is the corresponding base root. Thus h' is a graph homomorphism and h'∘j is the identity.

For every nonempty palette, the ultraproduct of lifts admits a triangle-avoiding edge colouring exactly when L(G) admits one. Restriction along j gives one implication. Pullback along h' gives the other, since a simple-graph homomorphism maps a triangle injectively to a triangle. In particular, countable triangle-coverability is equivalent for these two graphs. Combining this with the established countable-cover equivalence between a base graph and its free exponent-four lift yields
∏L(Gi)/U is countably triangle-coverable if and only if ∏Gi/U is countably triangle-coverable.

The argument applies to arbitrary nonempty Vi and to arbitrary proper ultrafilters U. Large supports in A contribute translated copies of the same lift. An uncountable-Ramsey construction through these lifted ultraproducts therefore requires a base graph ultraproduct already lacking a countable triangle-free cover.

## Proper-filter projection

Let F be any proper filter on I and U any ultrafilter extending F. The quotient projection from the F-reduced product of lifted graphs to the U-ultraproduct is a graph homomorphism. It is well-defined because F-eventual equality implies U-eventual equality, and it preserves adjacency because every F-large edge set is U-large. A triangle therefore maps to a triangle with three distinct vertices.

If the base ultraproduct ∏Gi/U has a countable triangle-free cover, the established base-to-lift theorem, the ultraproduct retraction above, and pullback along this quotient projection give such a cover of the F-reduced product of lifts. Consequently, a counterexample obtained from a proper-filter product of free lifts would force a base ultraproduct counterexample for every ultrafilter extension of that filter.

## The injectivity boundary

The cofinite filter on N gives an explicit failure of injectivity of the natural direct-sum map. Let every Vi be {0,1}. Define a(i)=0, d(i)=1, b(i)=i mod2, and c(i)=1−b(i). These four germs are pairwise distinct modulo eventual equality. At every coordinate,
e_a(i) + e_d(i) = e_b(i) + e_c(i).
Thus the nonzero vector e_a + e_d − e_b − e_c in the direct sum indexed by the four distinct germs maps to zero in the reduced product. The ultrafilter hypothesis is essential to the coset-isomorphism proof. The quotient-projection result above remains available for every proper filter.

## Relation to Ramsey transfer

The base-ultraproduct problem requires control of arbitrary countable edge colourings. Bartošová–Džamonja–Patel–Scow's Theorem 5.4 treats finite internal colourings for specified good, countably incomplete ultrafilters. Their Corollary 5.5 additionally assumes GCH for internal big Ramsey degrees of the whole ultraproduct. [Big Ramsey degrees in ultraproducts of finite structures, APAL 175 (2024), 103439, Theorem 5.4 and Corollary 5.5](https://arxiv.org/html/2211.12936v3#S5)
