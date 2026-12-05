# Quintic interval-scan counting receipt

Source commit `675808428b84c0808528d36ad178b3a3c7a3168b`. Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, compiled the source in a fresh directory using only its imports from Init.

```sh
/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -o QuinticScanBudget.olean QuinticScanBudget.lean
```

The command exited with status 0. Its complete stdout was

```text
'Erdos41.QuinticScanBudget.forbidden_length' depends on axioms: [propext]
'Erdos41.QuinticScanBudget.forbidden_mem' depends on axioms: [propext, Quot.sound]
'Erdos41.QuinticScanBudget.total_scan_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This proves the finite global charging calculation used in [UniformQuinticShiftExtremizers.md](UniformQuinticShiftExtremizers.md), including membership and the exact ordered list length of the witness set 3F−2F. The infinite B₃ construction in the accompanying note is a paper proof.
