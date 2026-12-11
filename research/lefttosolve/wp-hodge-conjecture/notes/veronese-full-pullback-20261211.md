# Native Veronese chart and pullback checkpoint — 2026-12-11

Native run 48741277526, job 149833864783, checks worker ec8e4ebd5d266e811a8d734cb3690527f12ff4bf. 196 strict module passes, 194 unchanged; no regressions. New theorem inventory (excluding definitions and abbreviations):

- `W863Veronese.chartRead_fill`
- `W863Veronese.differentiable_fill`
- `W863Veronese.differentiableAt_chartRead`
- `W863Veronese.injective_fill_fderiv`
- `W863Veronese.full_chart_image`
- `W863Veronese.smoothProj_full`
- `W863Veronese.smoothProj_variety`
- `W863VeronesePullback.contDiff_square`
- `W863VeronesePullback.contDiff_pull`
- `W863VeronesePullback.test`

Full projective space is smooth in its registered dimension via a local homogeneous coordinate normalized to one; the derivative of the chart has a left inverse obtained by differentiating the column ratio. Consequently its quadratic Veronese image is smooth of the same complex dimension. The square-map pullback now preserves the registered off-diagonal test condition: the holomorphic tensor-square lift provides the type condition, while exterior derivative naturality gives closedness. Together with the previously checked partial-trace pullback this supplies both test directions; chain-level equivalence remains a candidate.

Transport repair: give the square-map witness its explicit `Set.MapsTo Q Z (image Z)` type before passing to supported chain pushforward, avoiding unresolved membership constructor metavariables. Diagonal repair: bundle the partial trace as a continuous map explicitly, also in the theorem statement, instead of the nonexistent `ContinuousLinearMap.toContinuousMap` field. These are unverified edits, not new accepted theorems. No target or checker restrictions changed.
