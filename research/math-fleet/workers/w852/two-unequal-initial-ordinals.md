# Two unequal initial-ordinal summands

For infinite cardinals λ < κ, the following argument gives the Erdős 601 graph property at κ.ord + λ.ord in ZFC. In particular the first summand can be singular of countable cofinality, and the second summand can be ω. This is a mathematical proof to be kernel-checked. The previously verified initial-ordinal cases and ω+ω are used.

## Reduce to a bipartite rectangle

Take a ray-free graph on the two summands, with its finite orientation. Delete from the κ-sized left side every vertex named by a right vertex's outgoing list. This deletes at most λ·ℵ₀ = λ vertices. Every remaining left vertex now has only finitely many actual neighbors on the right, since each crossing edge must be covered in one direction. Use the actual neighbor sets in what follows. A rectangle with left cardinal κ and right cardinal λ suffices: each side in its induced order has its full initial order type, and its induced ray-free graph has a full independent copy by the verified initial-ordinal theorem. Their union is independent and has the required ordinal sum.

## Uncountable cofinality on the left

Partition the right side into countably many pairwise disjoint sets B_j, each of size λ, using λ·ℵ₀ = λ. Put A_j = {x : x has no neighbor in B_j}. Each x belongs to all but finitely many of the A_j. If cf κ > ω, a countable union of subsets of size < κ has size < κ. Since the A_j cover the left side, one has size κ.

## Countable cofinality and uncountable right side

When cf κ = ω and λ > ℵ₀, partition the right side into ℵ₁ disjoint sets B_j of size λ. Suppose every corresponding A_j is small. Fix a sequence of cardinals below κ cofinal in κ, and assign each j the first bound on |A_j|. Some single bound μ < κ holds for infinitely many distinct j, because the index set is uncountable. Select countably many of those j. Their A_j still cover the left side: a point has only finitely many neighbors and thus meets only finitely many of the chosen disjoint right pieces. But the size of their union is at most max(μ, ℵ₀) < κ. This contradiction produces the rectangle.

## The two countable cofinalities with right type ω

It remains to treat cf κ = ω and λ = ℵ₀. Partition the surviving left vertices into buckets by their exact finite sets of right neighbors. There are only countably many buckets. If some bucket has size κ, its finite neighborhood can be deleted from the right side. Otherwise their cardinalities are unbounded in κ. Choose a sequence of nonempty buckets A_n of strictly increasing cardinalities cofinal in κ, and one representative x_n from each. Give the representatives order type ω and keep the right vertices in their original order of type ω.

The induced graph on this ordered sum is ray-free. By the verified case ω+ω it has an independent set of order type ω+ω. Such a subset must have infinitely many representatives and infinitely many right vertices: if either intersection were finite, the sorted union would have type at most ω+m for a finite m, strictly below ω+ω. For every chosen representative, its entire bucket has exactly the same right neighbors. Enlarge the selected representatives back to the union of their buckets. This union has size κ because an infinite subset of the chosen indices is unbounded in ω. The selected right vertices have size ℵ₀, and the expanded rectangle has no cross edges. Internal edges of the expanded left side are handled by the initial-ordinal theorem in the first paragraph.

## Connections to the native modules

The unconditional finite-list coloring alone cannot produce a countable-monochromatic copy at κ of countable cofinality. Here the ray-free hypothesis is used directly on the representative graph, and allows the earlier ω+ω theorem to supply the infinite bipartite rectangle. The proof uses the ordinary cardinal partition of a set into equally large disjoint pieces, with no regularity requirement on λ. It asserts a positive family for the registered predicate and leaves the full classification open.
