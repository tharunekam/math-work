# Thirteen minors determine the ternary lower bound

Fix all off-diagonal entries of the Paley graph of order 17 at zero or one in the field with three elements. Every diagonal completion has rank at least 13. The table records thirteen 13-by-13 minors: each minor depends only on the nine diagonal entries indexed by either 0 through 8 or 2 through 10. Their union therefore involves eleven entries, and the six unmentioned entries can take any values.

The independent scalar modular-elimination script checks all 177,147 words on the eleven positions. In table order the numbers of words left unresolved are 64404, 24075, 9046, 3516, 1364, 552, 229, 100, 45, 20, 9, 2, 0. The final zero certifies coverage of all 129,140,163 completed matrices. The earlier independent full histogram also attains 13. The JSON records the actual row and column indices of each minor. Run `node ternary-minor-cover.cjs` to reproduce the JSON.

This finite computation is independent of the proofs in Lean. The lower bound for all ternary diagonal completions awaits a kernel proof.
