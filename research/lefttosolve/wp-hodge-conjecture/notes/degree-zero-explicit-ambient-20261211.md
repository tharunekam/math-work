# Degree-zero: explicit ambient index after native error

Run 48831540707, job 150146975031, checked bbf488e0aa7f0f214fa1d48c55722d5c7d3c9416 and failed the original compiler gate (exit 1). It establishes two concrete problems in the prior attempted repair: narrowing the open list hid `W863AugmentedCone.smooth_vertex`; the local notation `E` is bound to the surrounding `n`, not the shadowing explicitly bound `n` of the filling theorem. Both serial JSON invocations reproduced the errors. The subsequent unknown-constant and sorry warnings are not acceptance.

The proposed repair restores the specific `smooth_vertex` import and uses fresh binders `m e Y` with explicit `HSpace m` throughout the filling theorem. This keeps the original mathematical statement (up to binder renaming). In `normalize`, use one `simpa only` from the already verified connected-vertex formula, rather than a rewrite followed by an exact that could be unreachable. No checker or warning policy is changed. Native recheck required; no theorem credit.

The mathematical reduction is augmentation of a boundary = 0, and the reverse uses the established identity `[c] = ε(c)[p]` and quotient-zero membership. All 200 previously strict-passed helper source hashes match. The H2 stock replay is a separate registered result, not additional theorem credit.
