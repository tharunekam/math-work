This one-file reduction concerns the registered step `oeis-a154258.R1.H2.R1.H2` for inputs greater than 450. Write `m = ⌊√n⌋`. If an eligible odd Fibonacci residual has no proper divisor strictly between 1 and `m`, its least prime factor shows it is either prime or exactly `m²` with `m` prime. On those prime-square inputs, a second surviving residual distinct from `m²` therefore supplies the required prime.

The file proves the implication from the two registered hypotheses and its converse, `exact_conditions`. The two sieve existence statements remain open.

### Verification

The unmodified upstream checker accepted the actual fork commit `112af901f5eed692d2b82ec93fdf382adba34dcf` with exit status 0 and no Lean warnings. The single added file has Git blob `477cf6600da046c1543d55c1a7f18badc7afef40` and SHA-256 `985262b36e28fca4247196a9ef1f365f2840ceaff3a9e23557f34eef190c6884`. Its parent is upstream main at `a4406c49e751a9e0d29d8fea5bebf2e25e935b46`.

Lean 4.33.1 (`819816b2e0a3`), Mathlib `0df444a360ea`, and Formal Conjectures `9097e2f90e66` were used. The audit reported only `propext`, `Classical.choice`, and `Quot.sound`.

```bash
OMA_CHECK_GIT_SOURCE=1 OMA_FC="$PINNED_FORMAL_CONJECTURES" bash tools/check.sh reductions/oeis-a154258.R1.H2.R1.H2.R1.lean verdict.json
```

[Exact command, input hashes, compiler output, and accepted verdict](https://github.com/tharunekam/math-work/tree/45c217ac201078ee3cba4fe9ed3cd3a4bc192f63/research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/verification/fork-112af901f5eed6).
