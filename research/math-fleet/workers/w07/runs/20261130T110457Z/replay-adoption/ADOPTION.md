# W07 adoption of the accepted replay repair

The exact registered replay proof `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1` is adopted under worker generation 7 and target generation 2. The accepted source is commit `449ed3ebf58eaf5707718023031939a2887cfb79`, SHA256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`, Git blob `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea`. Its 8,302-byte guarded compiler input passed the unchanged official checker in [run 46390774112](https://github.com/tharunekam/open-math-agents/actions/runs/46390774112), with only `propext`, `Classical.choice`, and `Quot.sound`. The [independent receipt](https://github.com/tharunekam/open-math-agents/blob/ba4263f8b6f62e4aa282eea5d1dae911552b88c9/research/math-fleet/workers/w03/runs/20261130T035409Z/w07-replay-helper/native-46390774112/TRIAGE_ACTUAL_REPLAY_RECEIPT_REVIEW.json) binds the actual source, guard, compiler/dependencies, invocations and exits.

The previous owner's source failed at four elaboration expressions. The repaired source changes those expressions and preserves imports, statements and the exact `OMA.solution` guard. Its accepted receipt is reused; the unchanged helper request is not rerun. The prior owner record is retained verbatim in `PREVIOUS_OWNER_RECORD.json`.

## Clean publication head

Commit `b91192d2a0f46937d7fd362c64c38182b3ade1ad` has parent main `86dc546371dc9a41ca4c4f7bc791dcef991ba2d9` and adds exactly one file, `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean`, with the same accepted blob. The exact path was absent at that immutable main snapshot (literal HTTP 404), and the independent admission checks found the registered parent, checker, catalog and normal workflow unchanged, with no matching canonical branch or PR.

The coordinator binds official verification to a commit head. The receipt for `449ed3e…` therefore remains bound to that source. The clean one-file commit requires its own official receipt before publication. The owner checkpoint anchors it as a second parent; no canonical publication branch or PR is created at this point. The checkpoint changes only run evidence and STATE, so it does not trigger the old replay workflow. A separate one-parent commit changing only the reviewed owner workflow and driver requests the clean-head check. The canonical proof in the owner working branch can then be reconciled without matching the new runtime-only trigger paths.

## Exact scope

This is the intermediate registered R47.H1 replay implication. The parent balanced-support existence hypothesis H3 remains outside this proof. No parent conjecture or root Erdős 1052 completion, merge, or normal-CI success is claimed here. All task source and publication writes remain in `tharunekam/open-math-agents`.
