# Exceptional finite graph pairs in the Erickson spectrum

For 116 pairs of positive integers `(c,m)`, the graph witnesses give an exact coloring with `c` colors in which no infinite subset has exactly `m` colors. The generated Lean declarations prove `¬ P c m` from the W842 homogeneous three-class theorem and its checked finite spectrum. Each theorem enumerates the prefixes of its own three class sizes. The 116 witnesses have 2,474,410 such prefixes altogether.

The source of the 116 rows is the `graphs` field of the balanced-support witness packet in commit `796ca55cc19016987a9b75f19d710736cda70b9f`. The 1,879 affine rows in that packet are a separate mathematical family. The W842 homogeneous graph construction credits @ordinarybob. Its Lean bridge and the three-class import are pinned to the accepted source `baf1c20bea94f7f208409ac1c1f30536b9f0767f` from native run 47648755748.

The theorem `EricksonExceptionalGraphs.graph_exclusions` uses membership of `(c,m)` in the published list `graphPairs`. Every individual exclusion also has a closed declaration `EricksonExceptionalGraphs.avoid_c_m`, with the two numerals substituted in the name. The fresh import in `lean/Audit.lean` binds each one to its exact type and reports the axioms of all 117 declarations.

To regenerate, run `python3 generate.py witnesses.json output-directory` with the pinned witness file and compare stdout to `inputs.json` and the output to `lean/`. The hosted verification workflow binds the canonical relatives, installs the original Lean and Mathlib pins, and compiles the four previously checked prerequisites and the 17 new modules. Its resulting `verdict.json` records acceptance after a successful fresh import.
