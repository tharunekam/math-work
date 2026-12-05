# Fixed-shape tableau bijection for MO 270482

The claim at 4c32ee0c06f27e47a6ea8c1ce4c1bbd1b0d94603 covers the single canonical file `proofs/mo-270482.lean`. The official desk caught up with the upstream statement after that commit. It then issued a live lead proof assignment for this exact file, with zero other workers. The first upstream re-fetch after the claim showed `f97ead2fcafe1e6643ad7760676cbe567e7fb1a4`; the exact live signed queue and the all-author PR search were empty. The 41 source-author branches contained only Stefan2git's original statement. The public assignment credential is held separately.

## Shapes and coordinates

Fix a Young diagram λ with p cells inside an m-row, n-column rectangle R. Write μ for the 180-degree rotation of R minus λ. Every step keeps λ fixed. The coordinate types `BoundedTableau` and `StandardTableau` are the definitions from the immutable upstream statement, blob `21affd4c5117ef605fa333e630a47c90f37c15d9`.

## Factor maps

- `HookModel.lean` defines one hook index per cell and one content index per cell. Each hook has one entry for the cell, every cell to its right and every cell below it.
- For a straight shape S, fit the Novelli–Pak–Stoyanovskii bijection between a standard filling with hook indices and an arbitrary distinct labeling on S. A 180-degree rotation and reversal of labels turns increasing fillings of the skew complement into increasing fillings of μ.
- For each bounded semistandard factor, use a direct bounded hook–content bijection. The two instances have shapes λ and its transpose with alphabets of sizes m and n. Their content indices at (i,j) range over m+j−i and n+i−j choices.
- Prove a multiset equality of hook and content lengths. The content lengths for these two instances together with the hooks of μ equal the hooks of R together with the hooks of λ. A row-boundary word gives both hook-difference multiplicities and content counts.
- Factor an arbitrary labeling of R into the p-element subset of labels used on λ, the order of those labels, and the order of the complementary labels. Reindex the label subset by any fixed enumeration of the rectangle cells to give the canonical powersetCard factor.
- The factor maps yield a concrete equivalence after equipping each side with the same nonempty finite tag. The image of each tagged input induces an edge of a regular bipartite multigraph. Hall matching cancellation gives a partner of each actual tableau tuple supported on an edge of this equivalence.

## Bounded hook–content construction

Use one-based entries on zero-based cells. A content entry at `(i,j)` ranges from `1+i−j` to the alphabet size, a signed hook ranges from minus the arm to the leg, and the tableau has weak rows and strict columns. Algorithm HC slides a distinguished entry through a column-major suffix. A right move replaces the old entry by the right neighbor plus one. A down move replaces it by the lower neighbor minus one. The hook records the endpoint row and horizontal displacement.

For the reverse step, each nonpositive hook in the pivot column decodes a possible origin. Read each successful path outward from the pivot with right ordered before end and end before down. The forward endpoint wins this comparison. A surviving hook above the endpoint was shifted northwest, and the new forward path contains a vertex strictly east of its new origin in the same row. An unchanged hook below the endpoint follows its old reverse path until it enters the endpoint column. Every vertex still strictly east of the endpoint lies strictly below it. A successful path's horizontal edges give a lower row bound in every column and certify that both kinds of competing hooks reach the pivot.

`HookContentStepPriority.lean` combines these inequalities with deterministic path comparison. `HookContentForwardInverse.lean` replays the entire forward image on an arbitrary integer grid. `ReverseScan.lean` uses the reverse moving-hole, column-floor and entry-bound invariants to obtain a signed content tabloid from each exact tableau and hook pair. `BoundedTraceEquiv.lean` connects these two directions to the finite factors. These modules are undergoing pinned Lean verification. The separate executable unrestricted-grid survey checked 36,088 insertion steps, including 2,742 shifted upper hooks and 33,139 unchanged lower hooks.

## References

- Greta Panova and Piotr Śniady, *External powers of tensor products as representations of general linear groups*, original version, Problem 1.2. https://arxiv.org/abs/1705.07604v1
- Piotr Śniady, MathOverflow 270482. https://mathoverflow.net/questions/270482
- Jean-Christophe Novelli, Igor Pak, and Alexander V. Stoyanovskii, *A direct bijective proof of the hook-length formula*. https://doi.org/10.46298/dmtcs.239
- Christian Krattenthaler, *Another involution principle-free bijective proof of Stanley’s hook-content formula*, J. Combin. Theory Ser. A 88 (1999), 66–92. Algorithms HC and HC* in Sections 2–3 provide the finite-alphabet slides and the candidate order. https://arxiv.org/abs/math/9807068
