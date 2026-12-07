# Physical coordinate search with one invariant spread

Suppose a Steiner 2-(66,6,1) design has an order-eleven automorphism and one invariant parallel class. Among the [canonical incidence matrices](../README.md), 565 have the one-triple type in all six point orbits and exactly one wholly transversal block orbit. The present coordinate search examines those matrices without imposing an additional design automorphism. The initial exact run excludes **65 distinct matrices**. These include every one of the 33 matrices with the minimum 96 normalized two-layer anchors, and 32 further matrices with 104 anchors. A total of 6,496 anchor placements and 242,313,822 row-position search nodes were checked. None reaches five fully placed layers.

## Cell shapes and gauges

Let each point layer have coordinates in the eleven-element field. Normalize the chosen transversal to contain zero on every layer, using the independent choices of the six coordinate origins. The other twelve base blocks are represented by a six-by-twelve multiplicity matrix. Inside a layer the five unordered difference classes must each occur once. In the tested one-triple type there is a single three-point cell, two double cells and five single cells among the remaining twelve blocks. Enumerate three-sets up to translation, retaining precisely those occupying three different undirected differences. Assign the two unused differences to the two double cells in either order. This gives twenty shapes on a layer. The search also supports the other combinatorial type, in which five double cells use the five differences in arbitrary order.

When a new row is first touched by a placed layer, its base-block origin is still available. Set that cell's shift to zero. The other cell shifts of the same block are physical variables. On the very first layer the simultaneous nonzero scalar on every coordinate permits only one representative per scaling orbit of shapes. The search derives these representatives by actual multiplication and normalized translations.

## Anchor counts

For two point layers, a common cell contributes the differences between its two internal shapes, shifted by their relative origin. A repeated difference inside a cell rectangle makes the pair impossible. The remaining rectangles must tile ten field elements, since the transversal already supplies zero. An isolated singleton difference can fill any remaining position. For each multiset of nonsingleton rectangles, place its first rectangle up to translation and enumerate pairwise-disjoint positions for the others. If there are $s$ remaining singletons, each placement contributes $(s+1)!$ refinements: $s+1$ choices of the common translation that leaves zero unused by the rectangles, followed by $s!$ bijections to the remaining slots. For each matrix the program selects the anchor pair with the minimum number of normalized placements.

## Completing all six layers

The solver maintains, separately for each previously placed layer, the eleven-bit set of differences already covered against the new layer. For a proposed cell, its possible shifts are the intersection of the allowed shifts against every earlier occupied cell in the same block. A lookup table computes these masks for every row rectangle and already-used difference mask. Select the cell with the fewest possible shifts, test each shift and restore the masks before continuing. On a full proposed geometry, the verifier develops all thirteen representatives and tests all 2,145 distinct physical pairs.

The [exact 65-matrix receipt](first-65.json) records the original matrix index, selected anchor pair, anchor count, layer order, and all row- and layer-depth totals. Run `node search.mjs search 0 65` to reproduce it (one JSON record per line). The [solver](search.mjs) processes half-open ranges in increasing anchor count; default bounds cover the full 565.

## Positive calibration

The very same coordinate and pair-coverage routines handle three eleven-point orbits. On the Bose orbit matrix with fifteen double-single blocks and one transversal representative they found sixteen literal base triples. Their elevenfold translates give a complete Steiner triple system on 33 points, including all 528 pair checks. Run `node search.mjs calibrate` and compare the [labelled witness](bose-33.json). This is a positive calibration of the coordinate solver. The original 133-point geometry would require further incidence even if an eligible 66-point direction design were found.
