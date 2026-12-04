# Exact exponent-seven proof plan

The target is the exact accepted H2, with one research placeholder. The plan is to prove a stronger unconditional bound for the same sole-repeated-prime exponent-seven shape, then use the target hypotheses to finish.

1. Extract the accepted `kernel_balance_one` finite-prime product equation and build the exact configuration predicate used by a generic sound certificate checker.
2. Audit and port the small generic checker/soundness closure from Mason Hargrave v6 (CC-BY-4.0, Zenodo 24734755), with preserved attribution and exact source hashes. No computational result is trusted without a Lean kernel check.
3. Generate a finite gap certificate for the fixed repeated part 3^7. Use independently checked child lemmas to keep each verification within the observed memory limit. The published search has hundreds of millions of raw search nodes, so estimate resource requirements before a full run and apply exact mathematical pruning.
4. Compose the certificate theorem and configuration bridge; run zero-hole, exact-signature, recursive-axiom checks through the upstream checker on a clean branch.
5. Push substantive milestones immediately, then submit only the final proof file(s) to upstream.

Existing strict descendant work remains owned by its original agents. Root w36 is still incomplete and has not been submitted as a solution.
