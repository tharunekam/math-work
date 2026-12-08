# Partial-layer Hall pruning for the 70-vertex cubic cage search

Research support for W878, not a registered proof or a stock verdict. Base worker commit 3a9648dc2704ce96adf78ce76670e5f0754e1ce4; the current C++ search blob is 4e530b65bfdc4de5aced0f8caf78fe4ca8c9e857. Preserve the normalization due to Sean McLellan (Oceanswave), and the classification attribution to Wong. The existing 22-mask certificate run is unaffected.

## Stronger necessary condition

Use the exact `ValidInc n R` and `linked R x y` predicates of normal/Normal35.lean. Let R be a completion and U an overrelation containing R. Fix a center x on either side (transpose for the other side). Let K be any subset of the six actual linked neighbors of x, not necessarily the whole layer. For each y in K define

    B(y) = { z : linked R y z, z != x, not linked R x z }.
    F(y) = { z : z = y or linked U y z } minus ({x} union K).

Then every subset T of K satisfies

    |union_{y in T} F(y)| >= 4 |T|.

Proof: each point y has exactly six linked neighbors, since its three incident lines each contribute two distinct other points, with distinctness guaranteed by ValidInc.pair. If y is linked to x, their shared line is unique and contains exactly one third point w. This w is linked to both x and y. By ValidInc.sq, w is their only common linked neighbor. Thus removing x and w from the six linked neighbors of y leaves precisely B(y), of cardinality four. For distinct y,y' in K, x is a common linked neighbor; if z lies in both B(y) and B(y'), it is another common linked neighbor, so ValidInc.sq forces z=x, a contradiction. Therefore these four-element sets are pairwise disjoint. Every B(y) is contained in F(y), since all R incidences are in U and no point of B(y) equals x or belongs to K. Summing the disjoint cardinalities proves the bound. Duality uses ValidInc.transpose.

The proof is valid at a partial node regardless of how many of the six children have been exposed. It does not assume that the known degree-deficient vertices are all far from x. In the C++ possibleBalls routine, use the currently marked same-side layer K and the existing closed two-step overgraph rows. Replace the condition pop(layer)==6 by 0<pop(layer)<=6 (pop(layer)>6 is independently impossible), and enumerate nonempty subsets up to (1u<<at)-1 rather than 63. The same forbidden/candidate soundness preconditions remain necessary. This is an additional negative-leaf rule; do not silently encode it in the existing pinned checker or certify it by native search alone.

## Strict improvement witness

The accompanying replay constructs the original normalized tree with residual seed mask 4397 and 25 legal positive/negative incidence decisions, then independently reconstructs the candidate relation with explicit sets and shortest paths. It verifies all marked degrees, absence of cycles of length <=8, all 70 overgraph radius-four tests, all existing degree-slot tests, and all 1,197 old Hall inequalities over the 19 fully exposed layers.

At side 1, center 4, the known same-side layer is {5,10,28,31}. Taking T={10,28}, the overgraph fronts are

    F(10)={6,7,11,23,29}
    F(28)={6,7,26,27}

Their union has 7 elements, strictly below the required 8. The new pruning test rejects this state although the old radius, full-layer Hall and degree-slot tests all pass. This is a genuine strict local improvement, not a measured full-search speedup. An independent binary non-symmetry traversal first found this state on its 630th visited node for mask 4397; the replay is independent of that traversal and of the production bit operations.

The Lean candidate PartialHall.lean formalizes the four-element disjoint-family argument against Normal35.lean. Its pinned hosted helper run must pass before it is integrated into a checker. The exact 70-vertex classification, packed candidate-domain soundness, and full stock verdict remain separate obligations.
