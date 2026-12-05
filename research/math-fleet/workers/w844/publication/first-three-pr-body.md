## Proofs

This batch advances the registered finite endpoint obligation `OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4`. It adds a reduction into four explicit bounds and proofs of its first two children, establishing the first three exact prime counts used by the parent argument.

| Argument | Exact prime count | Checked equality |
| --- | --- | --- |
| 28,006,150,079 | 1,217,243,858 | `W844T4.endpoint` |
| 204,778,727,327 | 8,190,661,670 | `W844T5.endpoint` |
| 555,157,672,301 | 21,351,698,638 | `W844T6.endpoint` |

The proofs use kernel-checked prime-count certificates. The remaining two children state the required bounds at 11,092,009,835,083 and 30,110,134,441,897.

## Submitted files

- `reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.lean`
- `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H1.lean`
- `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H2.lean`

## Verification

All three files were accepted by the unchanged upstream `tools/check.sh` with exit status zero. Each captured checker stdout and stderr is empty. The original verdict envelopes retain the complete checker diagnostics and axiom reports. The accepted theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

```text
Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib            0df444a360eaa60ab8c11dca51a86af692955474
Lean               4.33.1, 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
Upstream base      8c3b8129b20c62776ec233bb563cab3c44022ed4
Checked commit     fd34d2bc219bf2875a4f6657ccba4b32ae03dd8a
Public fork head   b87c346f09ce813266916858ab0e722de3b0aa37
Full Git tree      f6d33665f3d0a4d575f43c582e6a4a6931300234
```

The checked clean checkout and the public fork head have the same full Git tree. The branch contains exactly the three Lean files above. The registered prerequisite is `reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.lean`, blob `ef16c23edab3e656240a53630b59f6b570b7de88`.

```bash
OMA_FC=/path/to/formal-conjectures bash tools/check.sh reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.lean /tmp/reduction-verdict.json
OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H1.lean /tmp/h1-verdict.json
OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H2.lean /tmp/h2-verdict.json
```

The original receipts include the exact absolute commands, clean commit bytes, source hashes, Lean versions, exit statuses, and verdicts. [Checker run](https://github.com/tharunekam/math-work/actions/runs/47572306543) · [Tree identity and receipt index](https://github.com/tharunekam/math-work/blob/c26b90e1c5dda99f4f37558c86aa91221da55bdc/research/math-fleet/workers/w844/publication/clean-tree-acceptance.json)

## Attribution

The certificate development builds on @tushargupta-hy's prime-counting formalization and the registered reduction work of @VestigeClub. The counterexample is due to Khai-Hoan Nguyen-Dang, for Zhi-Wei Sun's conjecture. Existing source attributions are retained.
