# Checkpoint 10 — diagnose runner OOM and launch resource-monitored fast checks

Exact target remains IN_PROGRESS: nine exclusions verified, q7841 complete candidate unverified, q7321 unresolved, Target.lean has one sorry. No official target acceptance or publication claim.

## Concrete failure and correction
Diagnostic run47422066624 passed S00_conditions and preserved its verified receipt, then failed while checking original S01_cheap.
The complete raw job log records memory.current approaching16GB, exhausted swap, oom_kill changing to1 and runner shutdown signal15 at2026-12-04T21:01:17Z. No completed S01 proof acceptance is claimed.
The old monitor inspected only each process main thread's children and missed Lean launched from a Lake worker thread. The new monitor registers spawned processes and scans global parent/group/session/start identities, including reparented descendants.
Regression tests cover the missed threaded child, reparenting, pressure detection and aggregate RSS termination (observed0.217s). This is a resource-monitor repair, not a change to any proof statement or trust policy.
Pinned Lean's virtual allocator reservations rejected valid small proofs under4/8GiB address-space caps. Those caps were omitted. Actual compiler resource options are explicitly recorded: -M2048 -j1; aggregate owned RSS at most3GiB with capacity/availability reductions; MemAvailable≤2GiB and finite-cgroup pressure fallback;0.2s polling.
A control compiled all six direct-witness theorems with zero axioms under these Lean options.

## Focused diagnostic launched by this commit
Only the frozen fast variants run:
1. V51_fast:10 declarations; source SHA256194196e30f89ac5c38d4e710f3365dd590a574abf04471552f1ed4e711ee9178.
2. S01_fast:13 declarations; source SHA256daf7c5cf8e88c130fbfbceca1bef11284ddc0de6fc5ea7ebe0286ab67033e624.
Each exact guarded compile has a300-second ceiling and immediately uploads its raw receipt. S01 may run after a bounded V51 failure if that receipt uploaded. A full-helper launch still requires actual V51 success.
Shared checker engines, pinned dependencies, exact theorem predicates and positioned axiom audits are unchanged.
The old full candidate, reviewed separate full-fast candidate and current Target.lean remain frozen.
A separate measured core probe for the largest finite certificate used2.49GiB resident memory. Batching finite checks and using smaller valid divisor bounds are being developed as explicit resource improvements if required; neither is claimed verified here.

## Further exact search receipts
Four completed q7321-L v3 lanes0–3 supplied32 no-factor curves. All four original ZIPs and280 internal file digests were checked and retained. Their disjoint saved stage-two extensions are underway.
The q7321-L v2 extension completed all16 assigned curves at fixedB1=1m, B2=100m..1b with exit0/no factor;449.532seconds wall time.
Both original q9497 v2 artifacts are retained after their completion; no further q9497 work is scheduled.
The root-owned q7321 P-1 base7 residues at B1=10m were extended to requestedB2=100b. Both runs exited0 with no factor. Actual GMP-ECM intervals were1031183270..102431656210, and stage1 took0ms; all original residues were hash-checked unchanged. Complete commands, binary/input/residue hashes and raw outputs are retained.

## Fresh upstream/deconfliction audit
Fresh upstream main:b52e666293215e9797e2307d150db85eb3c88917.
No exact target or ancestor proof is present. Prerequisite blob6cec41e37edeaf20107c836a5a1753887fd4a031 is unchanged; check.sh, lint.py, oma_stage.lean and proof_checkout.py match the pinned checker.
The exact-ID GitHub search returned19 fuzzy open-PR matches. Every returned file set was inspected: none contains the exact target or an ancestor proof. The submission fork search returned no open Erdos1052 PR.
These are evidence checks, not a claim that GitHub's punctuation search exhaustively indexes all file contents.
