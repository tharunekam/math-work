# From the registered square tiling to integer solver constraints

The registered `OMA.S_mo_314229.Tiles (A : Finset ℕ)` gives a positive natural side `s`, natural origins `x k, y k`, Boolean rotations `r k`, containment of every listed tile, and precisely one member of `A` covering each unit cell with coordinates less than `s`. In the registered parent theorem each `A` is contained in `Finset.Icc 1 N`. This last hypothesis is needed to ensure positive short sides. The source is `statements/mo-314229.lean` (SHA-256 `bc55b1625cf997f5bce3a42712b4a7ab9b1383d68d50cd04ac28692b3ace23c0` in the pinned input).

## Coordinates

Order the distinct members as `1 ≤ k₀ < ··· < kₙ₋₁`. Embed naturals in the integers. Set `S=s`, `oᵢ=0` when `r kᵢ=true` and `oᵢ=1` otherwise. Width and height are then `kᵢ+oᵢ` and `kᵢ+1−oᵢ`. Their right and top bounds are `rᵢ=xᵢ+wᵢ` and `tᵢ=yᵢ+hᵢ`. The definition supplies containment. If a pair fails all four separating inequalities, the cell at `(max(xᵢ,xⱼ),max(yᵢ,yⱼ))` belongs to both rectangles, contradicting uniqueness.

The certificate reduction H2 supplies containment, separation and area equality on each board. Its finite unit-cell rectangles have cardinalities `k(k+1)`. Separation makes their union disjoint; containment includes it in the board. Equality of these finite cardinalities gives coverage. This recovers the coordinate hypotheses used here.

## Interior sides and scanlines

For a left side at `xᵢ>0`, consider the covered cell `(xᵢ−1,yᵢ)`. Its tile also contains row `yᵢ`; its right endpoint cannot exceed `xᵢ` by disjointness and must be at least `xᵢ` because it contains column `xᵢ−1`. This gives a neighbor ending at `xᵢ` with strictly overlapping vertical intervals. For an interior right side use `(rᵢ,yᵢ)`; it lies in a tile starting at `rᵢ`. The bottom and top arguments exchange axes. These are all contact clauses in the primary encoding.

For any integer `0 ≤ y < S`, tiles active at `y` partition the row into intervals. Their widths sum to `S`. The primary encoding requires this identity at 0 and at all starts and ends strictly below `S`. The active tiles are constant between consecutive boundaries, so this finite set of scanlines suffices for coverage on every row. The column assertions follow by exchanging axes.

The alternative encoding uses exact coverage at the product of cuts `({0} ∪ {rᵢ}) × ({0} ∪ {tᵢ})` inside the square. Any tiling satisfies this directly. Conversely, suppose a cell were uncovered. Take the lowest row with a gap and then its leftmost gap in that row. For a gap at `(x,y)` with `y>0`, the tile at `(x,y−1)` ends at row boundary `y`. If `x>0`, the tile at `(x−1,y)` ends at column boundary `x`. The uncovered cell would be an asserted cut pair. This proves sufficiency with the containment and separation clauses.

## Normalization and the scope of classification

The four corner cells have covering tiles. Select the greatest label among them. Rotate/reflect the square so that this tile is at the lower left. If necessary transpose the axes to make its horizontal extent the shorter one. These symmetries preserve all square-grid cells, side lengths, positive labels and coverage. A contained positive tile meets a corner exactly when it touches a vertical boundary and a horizontal boundary. Therefore its index is a sound case split and all larger labels may be forbidden at corners. Neither evenness nor a minimum side of 16 is necessary for the unbounded model runs.

For an inventory classification, block a previously coordinate-verified *sorted vector of labels*. This leaves every different inventory eligible regardless of its orientation, side length, or coordinates. The counts classify inventories, not layouts up to symmetry. Satisfiability/unsatisfiability and finite searches are computer evidence. The logical arguments in this document have not been mechanized into a Lean proof of the registered existence statement.
