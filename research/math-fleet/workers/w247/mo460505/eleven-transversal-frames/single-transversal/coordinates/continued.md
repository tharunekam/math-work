# Additional complete physical coordinate searches

The [original calibrated search](README.md) has now fully exhausted **90** of the 565 canonical matrices in the all-one-triple-type, single-transversal-orbit class. The 25 additional matrices use the identical physically checked coordinate solver. They add 76,396,385 search nodes. None produced a coordinate completion.

The full 90-matrix total is 9,096 normalized two-layer anchors and 318,710,207 exact row-search nodes. Their anchor-count distribution is 33 matrices with 96 anchors, 57 matrices with 104 anchors. The remaining 475 matrices are outside this checkpoint.

Replay with `node search.mjs search 65 90`. Each output record, including layer and row counts, is preserved in [positions 65 through 89](positions-65-89.json).
