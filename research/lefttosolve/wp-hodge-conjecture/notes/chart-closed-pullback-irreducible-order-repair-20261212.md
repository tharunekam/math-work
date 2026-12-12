# Closed chart pullback: rewrite irreducible smoothness bound (2026-12-12)

[Native run 48960702710](https://github.com/tharunekam/math-work/actions/runs/48960702710/job/150589025652) checked worker commit `e5f891eb43a5195c1baf131dbfc2d838c3bef6a6`. All 123 preceding strict pass records match exactly; 313 command records archived in [native receipt](../receipts/48960702710/native-receipt.json). The prior Preorder metavariable failure was replaced by a concrete error at line 54:4: `change` failed because `minSmoothness ℝ 2` is not definitionally equal to 2. Artifact 16611882036, sha256:15b3bd5bc1d488e9349dafa4b7a89cb69baaaa77c8c01e6a2a4d5a628d561808; ZIP not independently replayed.

## Candidate repair

The pinned [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean#L490-L498) declares minSmoothness via noncomputable irreducible_def and proves the simp lemma minSmoothness_of_isRCLikeNormedField. For real scalars, use that actual equality instead of relying on definitional reduction:

```lean
  have hr₂ : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
```

The remaining goal is reflexive. Candidate blob `f44dcd335e5e2ba66e1725eb014ea4dc859bafc6`. Full source otherwise unchanged; no theorem statement, hypothesis, manifest or checker modified. This is a source-level repair, not a compiler verdict. No new credit. The conditional closed-pullback comparison still requires actual ambient extensions; global extension, intrinsic de Rham comparison, singular-support geometry and divisor realization remain open.

## Publication

W390 archived signed landing 51395 and canonical exact blob f0a656fca1fac385d3a55379097b06f532c0a804 matched; H2 canonical 404, existing publisher intake exact blob 9831cb8d80bdf16b753c43f948796d0502a3d813 matched; direct site receipt and pending endpoints inaccessible; no duplicate filing. W390 unchanged; independent five- and six-path census baselines remain separate and incomplete.
