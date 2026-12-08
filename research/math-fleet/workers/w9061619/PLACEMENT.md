# Placing residual holes outside the four corners

For a board of side at least 17, every stripe-feasible residual signature of at most four cells has a realization by distinct physical cells outside all four width-four corner boxes. Every stripe-feasible layout survives imposing distinctness and exclusion of those four boxes. The tile disjointness, edge continuation and other local packing requirements remain separate obligations.

For a fixed row and column residue (r,c), the first three representatives are (6+r,c), (r,6+c) and (6+r,6+c). For the fourth, take (6+r,12+c) when c≤4, (12+r,6+c) when c=5 and r≤4, and (5,5) otherwise. Every choice has the prescribed residues. Either its row or its column lies between 4 and 12, inside every board in question and separated from both opposite edges by at least four cells. Each position in the requested residue list gets its own representative number, which also distinguishes repeated residue pairs.

`ResidualPlacement.stripe_placement_iff` combines this construction with `ResidualSignatures.sites_iff`. The finite check runs with `node replay-placement.mjs`. It exhausts 1,727,605 ordered words, verifies every selected cell on the 17-square and recovers the same two-axis signatures by summing over the resulting physical points. The independent ordinary Lean job checks the symbolic result for every side n≥17.

## The complete depth-15 boxes

For any width d and budget h, the central six rows beginning at d give a stronger placement whenever 2d+6 ≤ n and 6h ≤ n. For a residue pair (r,c) in position j of the word, choose the row d + ((r + 6 − (d mod 6)) mod 6) and column 6j+c. The row avoids both endpoint strips of depth d. The column determines j by division by six, so even repeated residue pairs give distinct physical cells.

For n≥36 and h≤4 these placements lie outside all four complete 15-by-15 corner boxes. Thus the signed constraints for the four-double-corner case already account exactly for residual stripes, distinctness and exclusion of the classified corner regions in the large-board range. Extending the holes to a packing still uses the edge and interior tile constraints. `DeepResidualPlacement.lean` contains the all-width theorem and the depth-15 specialization.
