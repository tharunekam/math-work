# A187142 finite-range proof in progress

Exact target: `oeis-a187142.R1.H1`. The fleet registry claim is w01 generation17, target generation1, run `w01-20261203-9b970b7031c0-finish`, control commit `c814ae960ffabafe1fdbc8c3fc960993fc97bd96`.

This target asks for the conjectured prime/twice-prime/four-times-prime shape only for 2 through13. The known minima are 2,7,14,19,61,94,151,211,436,604,844,919. These numerical values have not yet been connected to the actual Lean definition of the continued-fraction term set. No formal solution or novel mathematics is claimed by this checkpoint. The infinite tail remains open.

Fresh upstream tree inspection found the prerequisite `reductions/oeis-a187142.R1.lean` and no exact proof. Exact open-PR title/body search was empty and the desk board showed no teammates or notes. The desk claim endpoint returned503 twice; this is recorded as unconfirmed, with continued reconciliation required.

Work is partitioned within this single claimed target: a generic real square-root/continued-fraction transition lemma; integer cycle certificates through919; a generic stream and finite-cardinality bridge; and a natural-number infimum/prime-shape aggregation lemma. Compilation uses the pinned Lean4.33.1/runtime and the original checker. Computation is supporting evidence until all pieces compose into the exact registered theorem.

The accepted A162657 H2 proof and its receipt are preserved separately in the sibling a162657 run at commit41000a9c2701551d3ab88d98bcd2fc94eed293c5; canonical submission remains blocked and incomplete.
