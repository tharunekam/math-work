# Formal count of admissible row choices

The integer model accumulates histories only over the tail rows p>L. A surviving offset x is identified with its ordinary representative x%p=x; an excluded class kills at most one live offset. The set of choices avoiding a fixed list U of distinct offsets is the list [0,…,p−1] after deleting the labels in U. Consequently the length in every row is p−|U| and its actual entries are exactly the permitted representatives.

The staged OffsetLabels.lean source gives the explicit residue enumeration, membership equivalence and exact product count. If D is protected and T is a particular r-element ordered list of different extra stock positions, the number of assignments simultaneously sparing D and T is ∏(p−k−r). The ordered moment numerator is therefore (n)_r times this product. ConditionalOccupancy.lean proves the same count by splitting at each occupied class, providing an independent proof route. ConditionalStockSupport.lean proves the finite full-deletion existence criterion.

The pinned fresh core workflow on the preceding arithmetic sources is [47837032269](https://github.com/tharunekam/math-work/actions/runs/47837032269). The extra residue enumeration and support sources are staged separately until a checked receipt for their exact bytes exists.

FirstHitBounds.lean encodes the first-hit inequality and its factorial coefficient representation. Its pinned check remains pending. The separate finite census verifies the concrete residue-assignment counts by direct labelled enumeration.
