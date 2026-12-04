# force383 milestone — 2026-12-04 08:13 UTC

Exact target remains IN_PROGRESS; one original solution placeholder remains. No exact acceptance, submission or merge is claimed.

- Exact canonical root setup compiled in run 47292796789, commit 0484e263dc381d7379b1a0e75ace7e2d09be1b69: exit 0 in 14.648 seconds. All nine requested declarations, including both Witness constructors and solution_of_root_exclusions, use only propext, Classical.choice, Quot.sound. Root exclusions are still assumptions of the conditional wrapper.
- Component run 47292902925 compiled children_sound and preceding helpers with allowed axioms. It reported a natural-number spelling mismatch in oddCost_exponent_pos and an exponent lower-bound error in PureCap, then exit 137 after 500.279 seconds. The former has a concrete explicit-type fix; further compile validation is required.
- Numeric run 47293501763 ended 137 after 336.285 seconds with no compiler output: neither the 512-divisor leaf nor the full root search is accepted. The previous 64-divisor test remains the largest verified numerical leaf.
- New separable producer/checker, generic prime-weight mathematics, packet leaf bridge, and fast DP sources are archived as UNCOMPILED drafts. Exact Python validation covers 18,957 of 19,052 pruned leaves with one integer greedy heuristic. The remaining 95 leaves total 252,076 DP transitions. This is not a Lean timing or proof claim.
- The clean exact-target assembler has whole-search and explicit subtree modes, each under the 512 KiB source limit; neither assembled solution has been verified.
- A minimal ten-marker Mathlib-only prime-weight probe is queued on the independent exact-import workflow. It does not assert exact target acceptance.

Complete raw receipts are preserved as zipped files with length/hash headers.
