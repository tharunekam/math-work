# Green14.W_3_17.R1.H1.R1.H4

The exact H4 implication has a kernel-checked reduction to unsatisfiability of a 278-variable CNF. A complete contradiction certificate is still missing. The stock OMA checker has not run on this target.

## Checked evidence

- `KernelBridge.lean` contains the conditional theorem `Green17Bridge.h4_of_unsat` and the pure Lean RUP verifier `Green17Bridge.RUP.sound`. The file imports only `Mathlib.Tactic`. Its independent source review is in `../root-review.json`.
- The source generator uses 19,182 negative 3-AP clauses, 2,278 positive 17-AP clauses, 139 negative pairs at endpoint 278, two negative tail units, and one 15-literal positive suffix clause. DIMACS identifier (i+1) represents cell (i). It omits the red count assumptions, so UNSAT of this formula suffices for H4.
- `KernelAudit.lean` applies the conditional theorem at the exact H4 body extracted from lines 67–79 of `../../next-target-analysis/green-red-parent.lean`. The Lean-generated DIMACS was byte-compared with `../certificate/h4.cnf`. Both have SHA-256 `0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729`.
- The audit derives an empty clause on a two-variable test, rejects four invalid or incomplete test inputs, and proves the first real H4 trace addition (clause 21603) from its 34 cited input clauses. The 34-literal addition is a conditional consequence. The audit uses `decide +kernel` to verify these examples and reports only `propext`, `Classical.choice`, and `Quot.sound` for the four audited declarations.
- `KernelBridge-receipt.json` records a 10.620-second clean return. The combined final audit returned cleanly after 15.975 seconds, with a peak 3,128,788 KiB. This does not measure full-scale replay. See `KernelAudit-receipt.json` for its command and outputs.

## Remaining proof work

A trace for the exact generated CNF must reach an empty clause. Given such an ASCII LRAT, the following converts the transitive dependencies of that empty clause to numeric data. The converter rejects negative RAT hints in a required step. It can omit deletion lines and unneeded additions because every retained addition is rechecked against an indexed database of input clauses and previous consequences. It is an untrusted preprocessing utility.

```bash
python convert_rup.py completed.lrat green-certificate.lean.txt
```

The generated `greenCertificate` belongs alongside the frozen bridge in the one-file candidate. With the exact candidate import and theorem header, its proof would apply `Green17Bridge.h4_of_unsat`, then `Green17Bridge.RUP.sound _ greenCertificate`, and prove the resulting closed Boolean replay by kernel computation. The 524,288-byte source limit and full stock-checker limits (30 minutes, 7 GB) still require measurement on the completed proof. A first 1,001-conflict capped solver trace has no empty clause and is rejected by the converter.

Lean 4.33.1 also provides `Std.Tactic.BVDecide.LRAT.check_sound`. The tiny standard-library smoke case evaluated true but its direct kernel replay stuck behind Std hash/platform operations. `Mathlib.Tactic` alone does not expose the Std checker. These observations motivated the list-based RUP verifier. The frozen file does not depend on the Std implementation. `MANIFEST.json` holds compiler, dependency and source hashes.
