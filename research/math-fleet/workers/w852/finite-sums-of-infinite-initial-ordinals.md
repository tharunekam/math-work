# Finite sums of infinite initial ordinals

Let κ₀,…,κₘ be any nonempty finite list of infinite cardinals. Every ray-free simple graph on the ordinal sum κ₀.ord + … + κₘ.ord has an independent subset of the full sum order type. This mathematical proof extends the two-unequal-summands argument by treating equal cardinals and preserving rectangles under finitely many successive restrictions. The complete general statement awaits Lean verification.

## Two uncountable sides, including equal singular cardinals

Let X and Y be uncountable and let F(x) be a finite subset of Y. There are full-cardinality subsets X′ and Y′ with F(x) disjoint from Y′ for every x in X′.

If cf(|X|)>ω, partition Y into countably many disjoint pieces each of size |Y|. The sets of x missing each piece cover X. By the uncountable cofinality of |X|, one is of size |X|.

If cf(|X|)=ω, partition Y into ℵ₁ disjoint pieces each of size |Y|. Write A_j for the set of x whose finite F(x) misses the j-th piece. If each A_j has cardinality below |X|, fix a countable sequence of cardinal bounds cofinal in |X|. Some one bound below |X| bounds infinitely many A_j. Countably many of these A_j cover X, since a finite F(x) hits only finitely many of the disjoint pieces. Their union is smaller than |X|, a contradiction. This argument also applies when |X|=|Y| has countable cofinality.

A ray-free graph has a finite orientation, as proved in the existing EHM reduction. Apply the one-sided result to the forward lists from X to Y. On the two resulting full subsets, apply it again from Y to X, restricting the reverse lists to the surviving left vertices. The two final subsets avoid edges in both directions. This proves the two-side rectangle result for every pair of uncountable cardinals.

## Countable sides

If X and Y are both countably infinite, use the checked two-column theorem: any ray-free graph on two copies of ℕ has an independent set infinite in each column.

For an uncountable left side and a countable right side, first delete from the left the union of the countably many finite backward neighborhoods. Then every remaining left vertex has only finitely many actual right neighbors. When the left cardinal has uncountable cofinality, the one-sided lemma gives the desired rectangle. With countable cofinality, collect left vertices by their exact finite right-neighbor sets. A full bucket settles the assertion directly. Otherwise choose a sequence of buckets of strictly increasing sizes cofinal in the left cardinal. On one representative from each bucket and the countable right side, the two-column theorem gives infinitely many representatives and infinitely many right vertices, with no edge between them. Restore the selected buckets. Their union has the full left cardinality, and every vertex in each bucket has the representative’s exact right neighborhood. The reversed order of the two sides follows by symmetry.

## Simultaneous thinning of finitely many columns

Start with the entire set of each column. Enumerate the finitely many unordered pairs of different columns. At each pair use the two-side rectangle result on the induced graph on the current two subsets. Replace just these two subsets by the resulting full subsets. Every previously established cross-edge exclusion survives restriction, and every affected subset continues to have its original cardinality. Finite induction produces full subsets in all columns with no cross edges. For a single column this induction has no pairs.

Inside each final column, apply the verified initial-ordinal graph theorem. A subset of an initial ordinal with the full cardinality has that initial ordinal's order type: its order type is bounded above by the whole ordinal, and any smaller ordinal has strictly smaller cardinality. The induced graph on the subset is ray-free, so it has an independent copy of the original column. The union of these copies is independent and its order type, in the specified column order, is the prescribed finite ordinal sum. No comparison between the sizes of consecutive summands is required.

## Lean components

The native two-column lemma is `OrdinalRay.ray_or_finite_columns` and the initial-ordinal result is `OrdinalRay.at_initial_ordinal`. The paper’s countable exceptional case uses exact adjacency buckets. `WeightedRaylessRepresentatives.lean` develops their expansion. `LabeledFiniteRectangles.lean` develops the two one-sided arguments. `FiniteRightPartitions.lean` constructs a right partition with full fibers. Individual module receipts and the status of their full composition are recorded independently on the worker.
