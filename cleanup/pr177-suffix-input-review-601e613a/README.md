# Verified PR 177 suffix input binding

The original owner's suffix retry [47420077194](https://github.com/tharunekam/math-work/actions/runs/47420077194) passed **all 32 modules and all 224 required axiom reports** at source commit `258d6a52eba05c791e40647f033bce81cd197a00`. The nine suffix declarations are all accepted. The suffix module compiled in 8.207 seconds; the full source compilation and fresh audit took 267.402 seconds. No module failed or was skipped, no required report was missing or duplicated, and all reported axioms belong to `propext`, `Classical.choice`, and `Quot.sound`.

## What is proved

The accepted module connects all final 2,679 rows of the actual 56,519-clause SAT input to the saved counter and blocker formulas. The 2,017 counter rows occupy zero-based [53,840, 55,857); the 662 blocker rows occupy [55,857, 56,519). There is no gap or overlap. The exact comparisons preserve signed literals, clause order and multiplicity.

For a physical family whose northwest hole set has exactly three members and differs from every listed catalog triple, `suffix_physical` proves that each input row in [53,840, 56,519) evaluates to true under `extendedPhysical F`. The counter part needs only the cardinality premise. The same numeric assignment is used throughout, without assuming that the input CNF is satisfiable.

The first 53,840 input rows, the complete concrete RUP trace, and the canonical A214294 target remain separate obligations. This packet records a successful research-helper check. It supplies no official target verdict, canonical upstream acceptance or prize claim.

## Exact evidence

The raw successful receipt is retained unchanged at `receipts/run-47420077194/final-receipt.json`: **96,526 bytes**, SHA-256 `3f6ee5bc38d94bd6fe3a2664172430ddd1d0c0433f261c02871b444e3b077d66`. Independent download of artifact **15887841397** produced **38,705,472 bytes**, SHA-256 `8eaa9ae5ae19d5403162cfdb1c427f42faadf2e944237d2ca2894ff0c34960cb`, matching GitHub's digest. The receipt, immutable request, source hash inventory and actual compile ledger agree on all 32 modules, all 224 declarations, and 1,964,050 source bytes. Independent archive review also matched every compiled module and compiler-output digest, the raw axiom report sets, nine dependency heads, and canonical before/after pins. All cgroup max, OOM and OOM-kill event counts for the suffix stayed zero. No peak-memory measurement is asserted.

The saved Lean source is a byte-identical review copy of the owner's accepted file: **6,570 bytes**, SHA-256 `206cf40fded63065116e872a8246d71214260d8253c6eca7dcb45d15ba9b238c`, Git blob `611857aac630076d0cb7b3a2e155e81ce1e9116c`. Its generated `CatalogInput35` prerequisite is pinned by the copied request and original certificate archive; all other prerequisites are recoverable from the immutable owner source commit. The exact request is saved under `receipts/run-47420077194/helper-request.json`. The owner's checked runner has SHA-256 `d503d12875bdecf73077ef2ee9a5ec1f68739416e0b867d40453b2cbb6363c14` at the same suffix-v2 packet path.

## Diagnosis and coordination

The original run [47417252631](https://github.com/tharunekam/math-work/actions/runs/47417252631) compiled 31 of 32 modules and emitted 215 of 224 reports. Its failed module used the reserved Lean token `matches` as a declaration name. The five parser diagnostics were followed by four missing-declaration diagnostics. The original 100,102-byte failed receipt is preserved separately; it is not represented as success.

The exact repair renamed seven standalone occurrences to `rowMatches`, leaving `matches_of_list_eq` intact. All other source bytes were preserved. The owner committed the same repair and ran the successful check. `repair.diff` records the complete change, and `review.json` ties both receipts to their source commits and preserves the nine final axiom reports.

This bounded cleanup supports [PR 177](https://github.com/tharunekam/math-work/pull/177) under claim `cleanup:pr177-suffix-input-review-601e613a`, run `e88d2515-completion-20261204`, generation 1. The [coordination comment](https://github.com/tharunekam/math-work/pull/177#issuecomment-7423528211) explicitly preserves the original owner's suffix, fast-cover and full-RUP lanes. This review created no workflow, launched no competing execution and made no changes to the owner's branch. Review completion is recorded in the operations ledger only after its merge is observed.
