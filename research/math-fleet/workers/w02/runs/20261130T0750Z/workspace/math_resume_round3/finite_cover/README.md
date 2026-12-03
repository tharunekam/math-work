# Finite minimum-cover recurrence

**Current status: kernel checked and independently audited.** The exact source and guard below passed owner run [46377223843](https://github.com/tharunekam/open-math-agents/actions/runs/46377223843) on the first attempt, with exit code 0 and all 44 required actual axiom reports. The independent audit is in ../independent_review/HOSTED_KERNEL_AUDIT.md. The source-checkpoint paragraph below is retained as historical provenance.

This candidate extends the 19 previously kernel-checked color-cover, decomposition, and minimum-order helpers with 22 independently reviewed lemmas. The appended code is a new formal implementation of a finite identity; the uniform asymptotic assertion in Erdős 1013 R2.H2 remains open.

The first 26,499 bytes of ColorCoverRecurrence.lean and the prior guard prefix are retained byte for byte. Their historical header describes only the earlier 19-lemma checkpoint. It is not the scope statement for the appended recurrence candidate.

For each integer q >= 2, the final theorem states that the minimum order of a triangle-free graph of chromatic number q+1 equals 1 plus the minimum, over all finite triangle-free q-chromatic bases F, of |F| + tau(F,q). The same base F supplies its order and its cover cost. Both minimum sets are proved nonempty, and the cover minimum is attained. The independent final guard expands the complete literal statement.

The endpoint q=1 is excluded deliberately: its proposed right side would be 3, whereas the next minimum is 2. At q=2, the recurrence gives 5.

## Historical verification status at source checkpoint

The 22 new theorem/guard pairs have passed independent mathematical and Lean source review and the unchanged owner verifier's lexical/import/assembly preflight. They have not yet passed Lean compilation at this checkpoint. The requested run must supply 44 actual allowed-axiom reports, one for each new declaration and its independent guard. Existing prefix results are not counted again.

The source SHA-256 is 07bbf17545bf6eae331db72729ef3ce0ebe75c16ae4909811fd9f7d85a54af21; Git blob 74627e0095b7683c0fbecb351c29a8959c2c1f34.

The guard SHA-256 is 1fba69f1f67f4fc23b11477a1445cbd0477d64029898c014b78e62963b357ae7; Git blob e05f6d436f41aa5fb5a2a1f88e964eb1250ec7d4.

This is a helper verification request, not an official exact-catalog proof submission. No novelty or unconditional parent closure is asserted.
