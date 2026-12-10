# Finite criterion for separated mixed weight

Session `sess-20261210-0111-c022`. Finite counting content of the passage from (38)–(39) to (40)–(41) in polarized-9c42, using W96, session3727 and e7c4. This is a research theorem on finite natural weights, not a registered parent proof.

Let W and V be the low weight sum and sum of squares; n the total remote population; E the sum of squared remote block sizes; K a positive radius; and q the ceiling of (2H−1)/(K+1). Let U cap each low weight. For each low mark a, assume that D bounds the total weight of low marks c with a<c≤A·a. All intervals, marks, separation and block-disjointness premises are the actual ones from [the verified finite collision theorem](../../weighted-incidence/session-c022/README.md).

The new `force_separated_mass` certificate is:

```text
q * ((n + 2K) V + 2(n+K) K U² + 4K (W D + T)) ≤ W² E
  ⇒  T ≤ Σ w(a) w(c)
```

Here the sum is over increasing low pairs with A·a<c that participate in a mixed edge at positive gap distance at most K. The premise contains no mixed-edge count. For T>0, `exists_separated_edge` gives actual low marks a<c with positive product weight and actual remote marks z<t in one indexed block at the required distance.

## Proof and limits

1. `ShortGapBudgetC022` derives gap injection from Consistent and Mark. At most K low pairs have positive gap at most K, so their product weight is at most K U².
2. `CloseScaleBudgetC022` partitions any selected increasing-pair family. Its loss from imposing A·a<c is at most W D by summing the actual forward neighborhoods.
3. `SeparatedMixingC022` combines both estimates with (38) and (39), retains the exact diagonal V, and cancels the positive coefficient 4qK without truncated subtraction. The unconditional budget inequality also holds for K=0; cancellation needs K>0.

All three exact new modules compiled under pinned Lean 4.33.1 with warnings as errors; ten exported results use only standard axioms. The final assembly also passed standalone kernel replay. The receipts distinguish the exact captured output from the reconstructed summary for the short-gap module. Compile the existing weighted-incidence dependencies first, followed by ShortGapBudgetC022, CloseScaleBudgetC022 and SeparatedMixingC022. Then run `leanchecker --verbose lemmas.SeparatedMixingC022` in the same pinned Lake environment with the math-work root on LEAN_PATH.

The criterion leaves the profile and uniform neighborhood estimates explicit. It does not show the scalar premise at a particular asymptotic scale, transfer normalized endpoint mass or overcome the isolation-scale obstruction. Those remain mathematical tasks for H2. No other session’s proxy or assigned-horizon work is included.

The local host went offline after the post-rebase checks. The three original source files and independent review were recovered as byte-identical Git blobs; any receipt reconstructed from the completed local output is labeled as such.
