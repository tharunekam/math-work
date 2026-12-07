# Two-spread root pencils

The parity argument in THREE-TRANSVERSALS.md reduces this case to layer profiles with one triple each. The integer enumeration has 78,060 labelled matrices and 112 classes under permutations of the six layers. After removing the 17 classes with a third spread, 95 new cases remain. `two-matrices.json` lists them in canonical order.

Matrix cases 0, 26, 52 and 78 have been completely searched using the pair-origin assembler. Their 432 valid anchor conditions account for 6,820,416 new-layer coordinate attempts. None extends to a complete direction design. The other matrix cases and the independent direct-coordinate replay remain open as of this checkpoint. This is a progress receipt, not an exclusion of the two-spread case.

Run `node two-transversals.mjs matrices` to regenerate the 95 matrices, or `node two-transversals.mjs 0 0 400 cover` to replay all anchors in matrix case 0. The optional mode `direct` uses the separate direct-coordinate origin enumeration.
