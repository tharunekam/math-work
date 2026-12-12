# Closed chart pullback: explicit extended-order repair (2026-12-12)

[Native run 48955428489](https://github.com/tharunekam/math-work/actions/runs/48955428489/job/150572179208) checked worker commit `292afe7277a7ca4a1ae5df1b80ed8a3204f5f0e3`. All 123 preceding strict pass records match the previous receipt exactly. The 313 compiler command records are preserved in [native-receipt.json](../receipts/48955428489/native-receipt.json). The final command failed at line 55:16 on `Preorder ?m.304`, at the anonymous reflexivity proof. The previous smoothness-order inequality diagnostic is no longer present. Artifact 16609256846, digest sha256:e54f204ccadbe11d011032ff6c63a50a8274b8a9b3f7bd6ceeeabb1811da1b5d; no independent ZIP replay.

## Candidate repair

The real chart has second-order differentiability via `contDiffAt_infty.mp hg 2`. Name the order witness separately, with explicit type `minSmoothness ℝ 2 ≤ (2 : ℕ∞ω)`, then expose the real-scalar bound as the reflexive extended-natural inequality. Also explicitly instantiate the order parameter of `closed_pullback_germ`. This avoids asking typeclass synthesis to infer a preorder from an unresolved implicit order. The full source, hypotheses, audit manifest, and checker remain otherwise unchanged. Candidate blob: `f59f0352e7cc9c4e409b0098bdf67d85615a47d2`. This is a source repair, not a Lean verdict. The three candidate theorems receive zero new credit until strict native acceptance.

This still addresses only the conditional chartwise closed-form comparison: ambient extensions must already realize the intrinsic pullbacks. Global extension, intrinsic de Rham comparison, singular-support geometry, and divisor realization remain open.

## Publication

W390: archived signed landing receipt 51395 and canonical exact proof blob f0a656fca1fac385d3a55379097b06f532c0a804 confirmed. H2: canonical proof lookup returned 404; existing publisher intake binds accepted blob 9831cb8d80bdf16b753c43f948796d0502a3d813. No duplicate filing. W390 branch and the independent five- and six-path census baselines unchanged.
