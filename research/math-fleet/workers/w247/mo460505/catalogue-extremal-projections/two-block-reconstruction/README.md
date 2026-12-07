# Unique reconstruction after deleting every point in two blocks

For each of the four published Steiner 2-(66,6,1) designs, erase all points in the union of any two distinct six-blocks and keep the surviving block traces on the labelled complement. The original design is uniquely recoverable up to permuting the erased points. The 40,612 block pairs across the four inputs give 1,324 symmetry orbits.

| Catalogue | Meeting pairs up to symmetry | Disjoint pairs up to symmetry | Changed reconstructions |
|---|---:|---:|---:|
| Zagreb 1 | 132 | 129 | 0 |
| Zagreb 2 | 132 | 129 | 0 |
| Zagreb 3 | 132 | 129 | 0 |
| Banakh–Hetman–Ravsky | 278 | 263 | 0 |

The [four-design catalogue](../fourth-published-design/README.md) identifies the published inputs, their generators, and why a solution of the 133-point problem must use a different local direction design. A simultaneous pencil switch at the erased points cannot produce a fifth isomorphism class from these inputs.

## Exact reconstruction

The two erased six-blocks intersect in at most one point, leaving a hole of size eleven or twelve. Every other block has a trace of size four, five or six. Each trace identifies its row because every pair of surviving points occurs in a unique block. A six-trace is already complete. An erased point that belongs to h empty blocks yields an exact partition of the surviving points into 13−h four- or five-traces. The ordinary side pencils have twelve traces. A common point of the empty blocks has eleven. In the twelve-point case an alternative extension with intersecting empty blocks would leave one erased point outside both and require a thirteen-trace pencil. Exhaustive enumeration excludes this in every such orbit. With eleven erased points, the empty blocks necessarily intersect.

Within each of the two empty blocks its ordinary point pencils are disjoint sets of trace rows. The side size is six in the disjoint case and five in the intersecting case. In the intersecting case the common pencil consists entirely of five-traces. The two sides each cover all four-traces once, because each of these needs one new point per side. Each five-trace must occur once altogether, accounting for the common pencil first. Each cross-side pair of pencils must meet in exactly one four-trace. These conditions suffice to recover every pair of erased points, every pair with one erased point, and every old exterior pair. The checker enumerates every individual pencil, every compatible side, and every compatible pair of sides.

There are genuine extra individual pencils. Nine disjoint-pair orbits of the fourth design admit sixteen ordinary pencils, and twelve meeting-pair orbits admit twelve ordinary pencils and three possible common-point pencils. One disjoint orbit of the first Zagreb design admits fourteen ordinary pencils. In all 1,324 orbits precisely two side sets and one full original reconstruction survive.

Run `node reconstruct.mjs`. The code checks all 2,145 pairs in every input and verifies the supplied generators on the 143 blocks. It exhausts all exact covers by branching on the least-flexible uncovered point and compares every output histogram with [the receipt](receipt.json).
