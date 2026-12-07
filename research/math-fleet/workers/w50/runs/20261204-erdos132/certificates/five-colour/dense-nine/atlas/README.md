# Six exceptional edges on nine labelled sites

For each of the 45 unlabeled simple graphs with zero through five edges, the table gives a target graph and a vertex permutation for adding any of the 36 unordered site pairs. Adjoining an existing edge is included. A loop contributes no pair. In the checked interpretation, the source and target graphs agree on every ordered site pair under the permutation. The 108 masks include the empty graph and the 107 nonempty graphs in the five-colour search.

`ExceptionalNine.coverage` proves by induction that a checked rule of this form covers any list of at most six pairs. `ExceptionalCharts.checked_chart` proves that each accepted table cell supplies a legitimate injective chart. `ExceptionalAtlas.full_coverage` is generated from the 45 concrete edge-augmentation pages.

The record `first-parent-kernel.json` contains ordinary stock-kernel acceptance of the generic induction, the complete unordered-pair inventory, route assembly and all 36 augmentations of the empty graph. The remaining constructive term checks have their own hosted and local runs. Recompute all table values using `node reconstruct.mjs transitions.json`, followed by `python emit_atlas.py transitions.json .` and `python grade_atlas.py . 0 44` with stock Lean 4.33.1 available in PATH.
