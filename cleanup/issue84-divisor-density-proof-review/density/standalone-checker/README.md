# Portable positive-density proof

[A382837DensityProof.lean](A382837DensityProof.lean) is the complete 168,375-byte proof with only `import Mathlib`. Its SHA-256 is `4a6be11dd2935500f142ded733ef430ce9b564dd7ba0e95836f4396d37801bf3`.

It proves the original qualitative positive-density statement with no hypotheses:

```lean
A382837Density.positive_density_exists :
  ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)
```

[Actual run 47279576129](https://github.com/tharunekam/math-work/actions/runs/47279576129), job 144861591697, compiled this exact file at commit `28221e7fc0db0d5e3c59468877f8ad8d6cb97c3a`. Both the source and the audit exited 0. All 147 declarations were audited; both density theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The deterministic generator preserves all 36 verified modular proof bodies. It removes local imports and encloses each retained body in an anonymous section. The original divisor statement is preserved byte for byte at the start; the density statement body is preserved with its redundant local import removed. There are no identifier renames or proof changes. The checker independently reconstructs every retained byte before invoking Lean.

[Archived evidence and independent replay](../../verification/run-47279576129/) include the original ZIP, all 24 raw members and the 27 harmless linter/deprecation warnings. [Research PR #103](https://github.com/tharunekam/math-work/pull/103) carries this distribution of the already merged modular proof in [PR #93](https://github.com/tharunekam/math-work/pull/93).

The formal lower bound is 1/40320. The earlier 1/210 progression is credited to Ivan N. Ianakiev. No exact numerical density is certified. This remains an unregistered research kernel verification; official statement review and canonical acceptance are separate. See [the source review](../SOURCE_REVIEW.md).

