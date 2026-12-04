# NW quadrant, axis 0: exact signed-counter soundness

**Status: uncompiled Lean source preparation.** The intended endpoint is `Packing35.Q0Axis0SoundnessReview.axis_exact_twenty_five`: for any Boolean assignment, satisfaction of these exact 629 CNF clauses forces the sum of the 49 signed input occurrences to equal 25. No auxiliary extension, physical assignment interpretation, full CNF result, or official target acceptance is established here.

## What this block contains

The verified 75,228-row base CNF has SHA256 `b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de`. The selected record is network 2, `q0_axis0`. One-based base rows 62,339–62,961 contain the 46 gate schemas; rows 62,962–62,967 are the six units. The standalone DIMACS slice preserves all row and literal ordering, with a 9,500-variable header. The original base stream is authenticated before slicing; the larger upstream archive is not duplicated.

There are 43 full adders and three half adders at zero-based global gate indices 129–174. Their 92 outputs are exactly 9,409–9,500. Their allocator starts at 9,408 because earlier networks have already allocated variables, but the input boundary uses only the 43 source variable IDs in the recorded 49 literal occurrences, all below 9,151. Twenty-five occurrences are positive and twenty-four are negative. Four signed inputs repeat: `3128` twice, `3129` three times, `-3123` three times and `-3124` twice. These counts include all six extra occurrences. A negative input contributes the truth value of its negated variable; it is not discarded or interpreted as a positive wire.

The output IDs in little-endian order are 9455, 9479, 9491, 9497, 9499 and 9500. The six units select `true, false, false, true, true, false`, hence value `1 + 8 + 16 = 25`.

## Source and dependency boundary

`Q0Axis0Soundness35Review.lean` imports only `SignedGateAssembly35Review`. It defines `signedBit assign lit` as `CounterGatesReview.bit (literalValue assign lit)` and writes each of the original signed occurrences explicitly in `q0Axis0InputSum`. Each gate's arithmetic equation follows from its membership in the corresponding concrete list and the accepted signed-gate interface; it does not assume a global conservation equation.

Five new level theorems prove that a level's incoming sum is one outgoing bit plus twice its carry sum. The frontiers have lengths 49, 24, 12, 6, 3 and 1. A sixth theorem combines the relations into the six-bit weighted output. `axis_formula_eq` identifies the literal 629-row CNF with the assembled gate formulas followed by the six units. Its proof uses the staged array-to-list, list-append, fold and substitution normalization pattern from the actually accepted Weighted V4 source. The old Cross-specific conservation and count theorems are not reused as facts about this block. The final three theorems identify the six unit assignments, derive their value 25, and compose this with conservation.

The Signed/Counter helpers and the exact Weighted V4 proof used as a generation template are bound to successful run 47289533678 and its verified artifact record. These earlier checks establish those dependency sources only. The new ten-theorem source is uncompiled. It neither imports nor depends on CrossFold, and a later auxiliary-extension proof would be a separate task.

## Reproducibility and evidence

`prepare_axis0.py` reads the pinned plan, gate/level ledger, schema tables, saved clause stream and the actual accepted source/receipt metadata. It reproduces each signed gate clause in original order, checks global row positions and fresh allocation, replays the counter's ordered pop/append operations, checks exact signed occurrence cancellation at each level, verifies units, and emits the Lean, DIMACS, selected gate/network records and `DATA-PROVENANCE.json`. The frozen generator supports `--check` to compare its generated files to the saved ones without writing them.

`verify_rendered_data.py` independently parses the emitted Lean literals and definitions without importing the generator. It compares all 629 clause rows and all 46 gate tuples to their original sources, then checks each signed input and frontier term, the weighted output bits and units. In a separate affine calculation it interprets `-v` as `1-x_v`, obtains the constant 24 from the 24 negative occurrences and verifies that all 86 nonoutput auxiliary coefficients cancel. Its actual local output is `RENDERED-DATA-CHECK.json`. These are finite data and algebra checks, not a Lean parser or kernel acceptance. No solver, network, sample assignments, new hosted request, or older hosted controls were run.

`SOURCE-REVIEW.json` records the completed independent bounded source reading; it found no concrete blocker and makes no kernel or resource claim. The manifest records the exact uncompiled candidate and supporting local artifacts. This block's source is separate from the full Pattern or CrossFold hosted requests.
