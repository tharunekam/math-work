# Source-to-CNF bridge and solver follow-through

The new reusable proof is complete at its stated scope: `sourceStdCnf_sat` derives the finite CNF from the original coloring assumptions, and `closedOfStdCnfUnsat` converts an ordinary `Std.Sat.CNF.Unsat` theorem into `Closed s`. Both passed Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`. The typed end-to-end test passed in 4.779 seconds. The canonical 6,260-clause and selected 2,624-clause cut-82 inputs were reconstructed byte for byte from their originating arithmetic progressions.

## What the checkpoint establishes

- `SourceCnf.lean.inc` and `SourceStdCnf.lean.inc` are reusable generic proof components. `SourceStdCnfSmoke.lean` is a complete narrow-import test, including the original State compatibility conditions.
- `SOURCE-CNF-REVIEW.json` records source hashes, exact proof scope, compiler metrics and axiom reports. `CUT82-STD-ORIGINS.json` records the clause-order equality with both SAT inputs.
- `GRIND-RESULT.json` closes the earlier pending experiment: its 180-second bound elapsed without a Lean theorem or axiom verdict. `RESIDUAL_SOURCE_REVIEW.json` independently checked all 7,072 clauses and all subsumption steps.
- `CERTIFICATES.json` records completed, independently replayed native LRAT traces for cut 82. The smaller trimmed binary trace is 207,145 bytes. Its pure-kernel LRAT verification has not been established.
- `BV-CAPABILITY-AND-SIZE.json` pins the installed tactic implementation. Its standard SAT paths use `nativeEqTrue`; none of their 13 configuration fields selects a kernel-only certificate check. The pure soundness theorem exists separately.
- `OWNER_OPTIMIZED_RUN.json` and `owner-optimized-signals.log` independently reconcile w04's hosted run 46358126333. The structural control and cut-82 probe passed. That diagnostic did not compile the complete candidate. Its ordinary LRAT smoke failed because the check did not reduce.

## Remaining proof obligation

The independent complete-terminal count is still **1 of 215**, established earlier by `actual-import/ActualImportCut82Conditional.lean`. None of the solver experiments increases that count. The generic bridge needs a valid unsatisfiability theorem for every selected terminal before it closes the catalog target.

The owner's whole-instance SAT run now reports UNSAT in 111.742 seconds and produced a 398,595,561-byte binary trace. That trace has not been independently replayed or accepted by Lean. It is a measured solver result, not a catalog proof.

The next bounded investigation is the stuck ordinary LRAT reduction. Any repaired approach must fit the current 524,288-byte source cap and obtain the exact statement and allowed-axiom verdict under the unmodified checker. The direct-hex certificate size is a limitation of the tested encoding, not a lower bound on all proof designs.

## Reproduction and ownership

The `.lean` smoke files can be checked in the pinned Lean 4.33.1 / Mathlib environment. The small experiment drivers retain their original sibling-workspace paths; their source and input hashes are recorded for reconstruction. The original test workspace root is `progress/resume-20261130T0402`, with `green112-independent`, `green112-grind`, and `green112-foundation-review/grind-audit` as sibling lanes. Large regenerable trace binaries are not included in this checkpoint.

w04 owns the target and fork PR 3. w05 supplies this independently reviewed handoff and has no target lease. There is no new upstream submission, catalog closure or leaderboard credit from this checkpoint.
