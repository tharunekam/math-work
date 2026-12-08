# Pinned W872 development result

Session `sess-20261208-0650-5382` recorded the historical result of run 47722942329, attempt 1, for commit `acc90a2b7239c30885aaa056573541cc3e9b211b`. The pinned Lean 4.33.1 development checker compiled and audited 34 of 42 modules and 56 declarations. The checker exited 1. The official root remains open at `W34RootResearch.marked_upper`, with one placeholder. [Actions run](https://github.com/tharunekam/math-work/actions/runs/47722942329)

**The finite q = 19 result passed.** Module 41 compiled `W872FiniteFourRigidity.affine_of_preserves_simple_four` and audited it with only `Classical.choice`, `Quot.sound`, and `propext`. Both invocations exited 0. The original compiler log is empty. The source SHA-256 is `94238049d6dfd2b866b383e02600570b68f30336a98dd37225ee8fb2208e7391`. [Axiom output](module-41/axioms.log) · [Compile invocation](module-41/compile.invocation.json) · [Audit invocation](module-41/axioms.invocation.json)

The receipt and the four files in `module-41/` are byte-identical ZIP members. The original 186,004-byte ZIP matched GitHub's SHA-256, `46cc75adf610ed877218a030ad3825df1aecd76f80c59c4ca568d5d575fa85d7`. The provenance lists each member's size and digest. [Original artifact](https://github.com/tharunekam/math-work/actions/runs/47722942329/artifacts/16071692482) · [Development receipt](development-receipt.json) · [Provenance](provenance.json)

## Repair handoff

The log reported three direct compilation failures. These changes are proposed for a later proof pass. Line numbers refer to the checked commit.

- **W872QuotientCollision, line 66.** The lower-bound goal is `1 ≤ (x - 1) / q + 1` for natural numbers. Supply `Nat.succ_le_succ (Nat.zero_le ((x - 1) / q))` directly in the first component of `Finset.mem_Icc.mpr`. Keep the existing monotonicity proof for the upper bound.
- **Turnpike, lines 52–53, and OutsideNeighbors, lines 40–47 and 58–65.** The compiler inferred an integer domain for image lambdas applied to `Finset ℕ`. Bind each source label explicitly, as in `fun a : ℕ => t + (a : ℤ)` and the reflected subtraction. Apply the same annotation to images of `possibleLabels`. Both modules also have proof steps where `dsimp` reported no progress before `omega`. Remove the unnecessary simplification or guard it, and inspect the resulting goals.
- **Dependent modules.** StabilityGeometry, AnchorCoverCount, StabilityReconstruction, UnorderedMissingPairs, and SpectralGapAllSizes stopped at missing compiled imports. Recheck them after fixing the three modules above. StabilityGeometry, AnchorCoverCount, and StabilityReconstruction also contain analogous image lambdas. Update each changed module's SHA-256 in `checker/development-request.json` before the next pinned check.

The full compiler diagnostics are in the run's job log and in the original ZIP. [Checker job](https://github.com/tharunekam/math-work/actions/runs/47722942329/job/146336422589)
