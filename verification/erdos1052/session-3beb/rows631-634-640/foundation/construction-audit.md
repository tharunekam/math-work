# Independent construction review

Session: `sess-20261214-0600-3beb`; reviewer: `/root/lean_setup`.

**The generated proof construction preserves the original contracts. Final row compilation and fresh kernel replay are still required.** This review does not mark any row proved.

The reviewed renderer is `row631/build_row.py`. I inspected its witness emitter, the unchanged `PureNumericDefault`, residual-composition and cached-adapter modules, the row selection, and all generated source manifests for rows 631, 634 and 640. The original row files read from the claim commit match all three source SHA-256 values in the selection. Each generated `position`, `accepted` and `closed` statement matches its original statement after whitespace normalization. Exact file identities are recorded in `construction-audit.json`.

## Why the generator is untrusted

The emitter computes proposed cursor literals using IO. These literals carry no proof authority. Every segment must prove the unchanged `checkSegment` boolean equals `true` with `decide +kernel`. The decision procedure compares the complete pending list, all remaining depths and state fields, and the remaining certificate code. The existing adapter theorem converts this check into the exact original decoder equality.

`advance_preserves_residual` preserves the denotation of the complete cursor. Its child splice retains every original child and the rest of the pending list. Reaching the segment fuel limit returns unfinished work; it never asserts acceptance. The assembly chains all 20 checked residual equalities, without re-evaluating their union.

The initial expanded certificate is checked by the kernel. The final use of `complete` also requires the initial literal state to be definitionally the original singleton with depth 55, lower bound 2048, tags `[31, 223, 607]`, and fraction one. The last cursor is exactly `([], 0)`, so its residual equality is `rfl`. The final theorem applies the unchanged `test_of_residual`, proving its configuration-validity, positive-base, cutoff and denominator guards independently.

## Checks and remaining gates

The foundation and both adapters have passed strict Lean 4.33.1 compilation and standalone kernel replay. Six audited bridge declarations use only `propext`, `Classical.choice` and `Quot.sound`. The generated theorem files contain no `sorry`, `admit`, custom axiom, `native_decide`, `unsafe`, `run_tac`, elaborator or macro declarations.

Each completed row still needs all segment and assembly compiles, root-qualified explicit `@` checks of the three original propositions, an axiom report, and independent fresh kernel replay. Review must be repeated if the recorded source hashes change. Historical CI artifact authentication and aggregate coverage reconciliation remain separate work; this review does not claim them.

`run_bounded.py` and `bounded_lean.py` are byte-for-byte archives of the executed shared runner. The runner serializes jobs with a file lock, watches the actual Lean process, bounds RSS to 3500 MiB and time to 300 seconds, and refuses to overwrite a reserved output prefix.
