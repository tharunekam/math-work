# Contact constraints for the recorded near-complete squares

The input consists of twenty-one disjoint 68-oblong placements in a 470-square. Each placement is paired with its known 31-oblong 350-square and has one missing label. The source masks and coordinates are fixed by the earlier physical replay.

For each placement, the empty region is partitioned into rectangles by the recorded largest-empty-rectangle procedure. Assigning the missing oblong to each gap in turn gives 978 contact models. Every existing oblong retains its label and its incident horizontal and vertical segments. All segment coordinates may move inside the square, and every oblong may rotate.

## Linear formulation

For a positive label k, the constraints are width+height=2k+1 and width,height≥k. Every remaining gap has nonnegative width and height. One original compatible axis separation is available for each pair of panels. The positive oblong areas already sum to 470².

The area of a relaxed positive tile is k(k+1)+t(1−t) with 0≤t≤1. Disjoint containment makes every excess vanish and makes every leftover gap have zero area. The root-targets reviewer independently confirmed this argument. Flooring all shared segment coordinates preserves integer positive dimensions, coordinate orders and zero gap dimensions.

Twelve shifted 350-square controls recover complete physical packings. All 978 target models report infeasibility in their first linear solve, using 163316 pivots in total. The recorded numerical runs took 583614 milliseconds.

## Exact certificates

An independent integer difference-constraint calculation produces a positive-weight directed cycle for every one of the 978 target models. Each edge is a coordinate bound, a nonnegative gap dimension or one of the tile bounds k≤width,height≤k+1. Summing a cycle cancels every coordinate and gives a strictly positive lower bound for zero.

The separate affine verifier reconstructs each inequality from unit-coordinate evaluations of the original segment model. It checks all 3388 inequalities and all 978 contradictions. It also verifies that every tile label in a certificate belongs to the chosen assignment.

All twenty-one original partial layouts and four complete physical controls remain feasible under their own dimension bounds. An independent brute-force comparison checks 36611 integer assignments across 256 small systems, with 38 feasible cases, 218 positive-cycle cases and zero mismatches.

The certificates cover the 978 assigned gap faces in these twenty-one recorded contact topologies. The source input is the row with the same index in gap-baseline-1956.json at W101 commit947630a5b2135343d42822881c6188241328c5c1.
