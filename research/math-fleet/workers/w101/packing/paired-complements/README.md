# Paired-domino complement CP-SAT search

The shared model and independent cell validator now accept keyword `tile_kind="domino"`. The default remains `"oblong"`. This change starts from the parent worker's exact partial-placement implementation at cd560e6c9d6b8879f09b747ca6e5f88f2920593d and retains `allow_partial=False` and its optional-placement behavior.

The new driver checks the existing raw-oblong positive and negative examples in both stripe modes. It adds a ten-domino 48-square, two impossible domino inventories, and exact optimal-area controls for optional raw-oblong and domino placements. Hosted execution is pending at this source checkpoint. The native scratch shell returned HTTP 502 on the current attempt.

Three complete, independently cell-checked first boards define the target complements.

| Prefix of domino scales | First square | Complementary square | Remaining scales |
| --- | --- | --- | --- |
| 1 through 48 | 112, first inventory 8028288a028 | 252 | 38 |
| 1 through 48 | 112, first inventory 88a0a02828 | 252 | 38 |
| 1 through 60 | 88, inventory 80d585fa | 374 | 45 |

All integer positions and both orientations remain available on each residual board. The model fixes the largest of the four corner labels to the lower-left corner, followed by transposition to make its width its shorter side. It imposes this symmetry only on a tile already occupying a corner. Boundary coverage, cumulative constraints, and stripe balances hold for every full square tiling.

Any feasible residual is independently checked cell by cell, combined with its fixed first board, and checked for the complete domino prefix. Each domino is then doubled and split into its two adjacent original oblong labels. A second independent cell check covers all labels 1 through 96 or 1 through 120.

A time-limited UNKNOWN result leaves the target unresolved. An INFEASIBLE result concerns its particular fixed inventory. No existing seven-case raw-oblong 196-square job is modified by this work.
