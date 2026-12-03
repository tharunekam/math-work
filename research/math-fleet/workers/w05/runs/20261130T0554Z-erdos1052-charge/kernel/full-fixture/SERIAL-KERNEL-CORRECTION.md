# Correction to the 54-anchor scheduling projections

The two-worker scheduling model is inapplicable to the 55 `decide +kernel` checks in either single-file candidate. Lean 4.33.1 serializes these auxiliary declarations in the checked environment. In particular, the projected 195.236-second gain from moving dependency chains earlier has no basis in concurrent execution of these checks. The earlier JSON schedules remain the historical calculation under its original assumptions. [Priority projection](PRIORITY-ORDER.json) · [Initial plan](../EXECUTION-PLAN.md)

## Evidence from the pinned implementation

The reviewed sources belong to Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Line numbers are for that commit.

| Source | Relevant behavior |
|---|---|
| `src/lean/Lean/Elab/Tactic/Decide.lean` 115–118 | The kernel branch sets `Elab.async` to false while calling `mkAuxLemma`. |
| `src/lean/Lean/Meta/Tactic/AuxLemma.lean` 43–69 | A new auxiliary theorem goes through ordinary `addDecl`. The 55 component equalities have distinct types. |
| `src/lean/Lean/AddDecl.lean` 162–188 | With asynchronous checking disabled, the call performs `doAddAndCommit` in the calling task. |
| `src/lean/Lean/Environment.lean` 34–73, 649–650, 1005–1068, 1123–1136 | Kernel environments form an ordered sequence. Conversion to a kernel environment waits on `env.checked.get`, and committing the checked branch resolves the promise for subsequent declarations. |
| `src/library/elab_environment.cpp` 22–45 | The bridge obtains the kernel environment before adding the declaration. The reviewed Git blob is `7d2814eed315f628f4f4dd6858662b7954fecde0`. |

Asynchronous elaboration may still overlap other work. Thread count also affects scheduling, memory and overhead throughout the process. The paired-kernel memory estimates and claims of reaching 1,800 seconds through two-way kernel overlap are superseded.

## What the measurements establish

The fast-logarithm 544-row fixture passed its finite check in 79.4 seconds, with a total process time of 114.441 seconds and a peak of 6,975,248 KiB. Scaling by exponent-iteration count gives 2,975.074 seconds of serial finite work for all 55 components, or 3,010.115 seconds with the fixture's measured 35.041-second remainder. This extrapolation uses one copied-statement subtree and one runner. Actual imports, cached components, throughput and startup costs can differ. A timed run of the complete exact source establishes whether it fits the 1,800-second gate.

The 433,304-byte exact candidates retain their verified source hashes and dependency order. The original has SHA-256 `f69d741959ba4cb9386af0314f1d31f924ff803773443a79f3c00b0115e7812b`; the reordered candidate has SHA-256 `d804a371623dbf36dac424b64731b99f1a30ff9ffb2babc99bc559430789bf5b`. Their static component equivalence and complete native witness coverage remain independently verified. [Source equivalence](PRIORITY-VERIFICATION.json)
