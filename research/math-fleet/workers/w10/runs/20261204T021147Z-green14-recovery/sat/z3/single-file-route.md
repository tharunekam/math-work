# Green14 child H1 verification routes

## Result and exact scope

The child adds `r (Fin.ofNat 217 101) = true` to the parent hypotheses. Its DIMACS differs from the parent by unit `102 0` and the updated clause count. The comment header is inherited from the parent. The child has 217 variables and 13,353 clauses. Its SHA-256 is `0bab378247ae952f061bac7bf90e9a1d0006a983e12829fbec056b7e951317cd`. Z3 4.13.3 returned UNSAT in 34.568 seconds with a complete textual proof. The normalized gzip is 19,662,312 bytes. The parent alone returned UNKNOWN at 120 seconds. See the separate receipts in `child1-attempt1/` and `attempt2/`.

## What the cached contract establishes

The cached `coordination/join-20261204.txt` lines 285–304 require the assigned import first, permit extra Mathlib imports, require same-file helpers, and limit checking to 30 minutes and about 7 GB. The only admissible axioms named by the contract are `propext`, `Classical.choice`, and `Quot.sound`. It prohibits double quotes, IO, native_decide, reduceBool, reduceNat, custom metaprogramming, and debugging commands. A separate certificate file and filename literal do not fit this contract. The coordinator separately reports a 524,288-byte source ceiling.

The child brief fixes the single proof path as `proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean`. Its required first import is `OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1`. Its theorem must have type `OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1`. The required reduction is `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean`. The cached brief reports it as merged. Confirm the exact prerequisite on current upstream main before filing. The parent has a different import, prerequisite, declaration, and proof path.

The locally present Git object list identifies `tools/lint.py` as `1de1860775096b64aa201a05483e73a5b8309d61` and `tools/check.sh` as `86418813a1ec40ac6f59c89920c7201c5788af1a` at cached commit `d75f41bab0b00a0e0a69b34db23a7e3e260c9b12`. Neither blob is present locally. The cached tree is insufficient to establish the current checker contents or the exact target environment.

## Compact bit-vector candidate

Extend the coloring to 218 bits by fixing bit 217 red. Each red three-term progression ending at 217 contradicts the negation of the desired endpoint pair. Earlier progressions violate the original hypotheses. Every blue fifteen-term progression lies below the red endpoint. For each positive step up to 108 the red starts are exactly the set bits of `r &&& (r >>> d) &&& (r >>> (2*d))`. For each step up to 15, start with the blue mask and intersect it with its own logical right shifts by `d, 2d, 4d, 7d` in sequence. The represented offsets become `0..1`, `0..3`, `0..7`, then `0..14`, each scaled by the step. Out-of-range shifts contribute zeros. The last mask intersection shares the offset 7d.

`pack_child.py` generates the 4,243-byte candidate sublemma `Green14ChildBitVector.lean`. It verifies that the expanded bit constraints simplify to exactly the 13,353 original DIMACS clauses, including multiplicity, and checks the operators on 22 masks at 108 steps each. The fixed mask compares bits 101, 108, 112, 217 against red and 109–111 against blue. The sublemma is uncompiled and does not contain the final Fin-to-BitVec bridge.

The ordinary SAT path of `bv_decide` introduces a native evaluation axiom. Lean's versioned 4.33.0 proof-validation chapter says the tactic creates a dedicated axiom per native computation. The bit-vector chapter still names the historic `Lean.ofReduceBool`; both accounts exclude this route under the project's three-axiom limit. The 4.33.1 patch notes list no change to BVDecide. The documented `BVDecideConfig` has no kernel-evaluation switch. `decide +kernel` is a separate tactic. Preserve the 4,243-byte file as an independently expanded encoding only. Its `bv_decide` proof should not be used for submission.

Primary documentation:

- Lean 4.33.0 proof validation: https://lean-lang.org/doc/reference/4.33.0/ValidatingProofs/
- Lean 4.33.0 tactic reference: https://lean-lang.org/doc/reference/4.33.0/Tactic-Proofs/Tactic-Reference/
- Lean 4.33.1 patch notes: https://lean-lang.org/doc/reference/latest/releases/v4.33.1/
- BVDecide configuration fields: https://lean-lang.org/doc/api/Std/Tactic/BVDecide/Syntax.html
- Pure LRAT checker and soundness theorem: https://lean-lang.org/doc/api/Std/Tactic/BVDecide/LRAT/Checker.html

## Pure-kernel alternative

Recover the historical source manifest, pure checker, exact child-branch correspondence, and axiom-audit receipt if available. The historical 215-module parent's artifact is reported at 25.65 MB compressed and over 16,000 cumulative CPU seconds. Bulk inlining would exceed the reported single-file byte cap. A reusable small checker or previously proved structurally matching subcase could still help this child.

For the new certificate, assign stable IDs to original and derived clauses. Extract the unit-propagation reason clauses for every required derived clause, then prune backward from the empty clause. Preserve literal signs, active premise IDs, deletions, and any RAT cases explicitly. Satisfiability follows from the original Green14 hypotheses under the mask assignment. A Lean soundness theorem for a pure hinted checker and a kernel-evaluated check of embedded numeric data could then give the contradiction. No external certificate, imported custom helper module, native evaluation axiom, or unproved preprocessing is needed by this design. The current compressed trace is over 37 times the reported source cap before source encoding. Measure the trimmed proof and exact compiled cost before undertaking translation. The existing Python replay checks a different trust boundary from Lean.

`KernelLRATProbe.lean` is a 4.33-targeted, uncompiled microtest. The formula contains one empty clause. Action 2 cites clause 1 to derive the empty clause. It calls the documented `Std.Tactic.BVDecide.LRAT.check_sound` directly and asks `decide +kernel` to establish its Boolean premise. Run in the pinned environment and audit `#print axioms Green14TrustProbe.checkedEmpty` from a separate guard. If Mathlib does not make the names visible, a scratch-only explicit Std import diagnoses that issue. The official proof's import allowance still applies. A successful microtest establishes API availability and trust for that path, independently of full-certificate size, elaboration cost and the eventual Green14 bridge.

The recovered `coordination/green14-offline/w04-LratTypedSmoke.lean` supplies a second, historically exercised interface. It constructs two contradictory unit clauses, an empty-clause action citing them, and calls `lratCheckerSound` with `by decide +kernel`. Prefer the typed route if its receipt matches the current pin. The archived source contains two explicit Std imports and diagnostic commands, so it is a smoke test rather than an official proof file.
