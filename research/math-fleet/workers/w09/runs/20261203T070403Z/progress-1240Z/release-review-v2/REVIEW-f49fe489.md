# Independent release review of MO 121687, v4

**Source-delta review passed. The official whole-file verdict is pending.** The 512,763-byte v4 proof has SHA-256 `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be`. Its v3 baseline has SHA-256 `c609e2eddac28990619edb45cc2cba6c61668f19c201990f09c0d3cef89b7600`.

I compared all 12,141 lines of both proofs, including whitespace and line endings. Exactly 382 lines changed, each by replacing the declaration keyword `theorem` with `def`. Reversing those edits recovers the complete v3 source. The edit manifest's 382 module/name pairs, final line numbers and declaration-suffix hashes agree with the checked source. No binder, hypothesis, proposition, proof body, option or numerical datum changed. The manifests select the same 229 input modules. I verified their individual source hashes and the identical prerequisite and final theorem guard.

I inspected the changed result types. They express equalities, arithmetic inequalities, their quantified or existential combinations, and the proof predicates `RefOK` and `CallBounds`. Every declaration still supplies a proof term of its original proposition. The selected declarations include all 465 occurrences of `decide +kernel` in 380 helpers. The other two are `denseTable`, proved by ordinary `decide`, and `moderate_call_bounds`, which combines its large-group lemma with finite case analysis. Both `MO121687.Full.coefficient_inequality` and the guarded `OMA.solution` remain theorems.

The pinned Lean 4.33.1 CLI frontend enables asynchronous elaboration by default. I read the single-declaration dispatch in `Lean/Elab/MutualDef.lean` at lines 1237–1243. Its asynchronous branch requires a theorem declaration. These ordinary definitions take the synchronous branch. In `Lean/Elab/Tactic/Decide.lean`, the kernel-mode tactic passes the proof to `mkAuxLemma` with async checking disabled. Thus the edit controls elaboration of the selected bodies while preserving kernel-mode evaluation of their certificates. Other frontend tasks may still execute concurrently. These source facts imply neither a bound on memory use nor a whole-file verdict.

| Reviewed source | SHA-256 |
|---|---|
| Registered statement | `4c08c8ab522b8853726ea140c928a06a012a1dcef055c7c5ae1b18d490e6a63e` |
| Pinned Lean declaration dispatcher | `73a278e79b6fa2a355c3076c40eec8f0cd607c8b68f21e1fa344b56d14e6c3b9` |
| Pinned Lean `decide` implementation | `99e84ce67778157e77d7261aa25b64ed72da16e9d1f60031cf2aa26f5ea6ee68` |
