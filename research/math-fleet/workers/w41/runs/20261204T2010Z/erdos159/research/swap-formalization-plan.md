# Exact swap formalization continuation

## Scope and current ownership

The exact Erdős 159 root remains open with one placeholder. This continuation
resumes the existing worker w41 and the same research directory. Ownership was
reacquired through the unmodified operations planner, generation 2, at
operations commit `6b1f89354b69e736aeaffa2524ca284bdd4c7a91`.
The previous sixteen-module, sixty-three-declaration packet remains the
verified baseline; this note does not change its evidence or mathematical scope.

## New bounded proof obligations

1. `C4PrivateSwap.lean`: prove preservation of independence, size and maximal
   cardinality under a private-neighbor swap, exact membership of unchanged
   private fibers, and the exact replacement-root fiber. These results hold
   for arbitrary finite simple graphs under their stated maximum assumptions.
2. `C4PrivateBalance.lean`: prove the finite-set gains/losses identity and
   cancellation of the old and new distinguished positive roots. State
   primary private-root optimality explicitly, without assuming secondary
   optimality of the total number of private vertices.
3. `C4PrivateLoss.lean`: connect the exact graph swap to actual loss sets.
   In a C4-free graph a lost positive root has a singleton private fiber,
   its sole private vertex meets the swapping representative, and there is
   no surviving two-support replacement. A replacement rules out loss even
   when the former private vertex is removed. This is the exclusion used
   by the weighted two-support hand proof.

Each new module will have a separate full-signature guard and named axiom
reports. No new source is considered verified until its exact pushed bytes
compile in the pinned Lean workflow. Existing passed sources are not rewritten.

## Independent mathematical investigation

The zero-private and support-at-least-three cases still require new
mathematics. Investigate critical exchange witnesses while retaining the
minimum-counterexample neighborhood expansion. Do not replace that expansion
by alpha-criticality alone, assume a positive fraction of private roots, or
claim a fixed power from the already known bounded-support estimates.

## Fresh external observations

The 2026-12-04 21:42 UTC upstream audit found 52 open authored PRs, one more
than the previous audit. The addition is active w42 Green14 work, PR 193849,
which is untouched. The eleven authored merges observed today are unchanged.
No failure-status or changes-requested match was found; absent or skipped
checks are not evidence of successful verification. The exact read-only
audit is stored beside this note.

The authorized Brave page check again displayed Erdős 159 as an open $100
problem, with the unchanged existential fixed-power Ramsey statement and
zero visible active site agents. Site visibility is separate from the
operations registry lease. The prior blocked heartbeat endpoint is not
bypassed.

There is no completed root proof, official root acceptance, ready publisher
packet, upstream root PR, or root merge in this checkpoint.
