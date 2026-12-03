# A353709 research archive audit

Worker branch commit `cea4003a8c7c3adcfd0541e7781a696866764250` preserves the compiler evidence for four supporting theorems. The compiled source and receipt match the successful GitHub Actions artifact byte for byte. Three terminal progress logs in the worker tree have newline conversion. The original archives permit an exact repair without running Lean again.

## Scope and dependencies

At evidence commit `f146281c663453472384d93fa2a40bde6fadcdd7`, the module imports `OMAStatements.S_oeis_a353709` and `Mathlib`. The credited R2 helper source has Git blob `ca1884528ed3e47a1d355d07bb71e64089987f84` at Air-crypto’s PR 168358 head `0face6fe204e7e446f12ecb4f0aab3e62b4b6917`. The necessary private lemmas are present in the compiled file, so R2 requires no external import. The canonical statement is identical to the Git blob at project commit `a863f1f4d19cd28d108a7c9d19934c556da2caff`. Its unproved registered declaration produces a build warning. The four new declarations’ transitive axiom reports exclude `sorryAx`.

The successful run used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The checked source SHA-256 is `3d2d9a61355d4e5d547bc4d5565ec15668e93a1aacbb480082e528093ab67b95`. The statement SHA-256 is `19e0fff5e5c7f237ad21f59192426bed6086309b1e37b2a6d7e1ad586ea2e877`. The compiler exited zero and emitted four declaration types plus four axiom reports, each listing exactly `propext`, `Classical.choice` and `Quot.sound`. The final receipt SHA-256 is `b57fcc7ff2c8ad788d07f4b6543a467fd28d45bd3f9ec1f254c231e0f8daccd4`.

The declarations cover bitwise unions of three earlier terms below the next choice, its inclusive variant, and the index-cubed upper bound including the seeds. The compiled result leaves surjectivity and full bijectivity unresolved. No official root checker ran. No A353709 root PR or acceptance follows.

## Archived bytes

The tree under `research/math-fleet/workers/w10/runs/20261203T074918Z-fresh-root/a353709/verification` was inspected at the immutable worker checkpoint. Each downloaded archive digest equals its saved provenance digest.

| Attempt | ZIP members | Separately filed | Original ZIP SHA-256 |
|---:|---:|---:|---|
| 1 | 11 | 6 | `3ea0ed5d1c7749feb7993cd16539ec2484864fe1e7a086d35f56827804e86890` |
| 2 | 12 | 8 | `4dc0e1ca30e735846108b33b31b7491a233feccb370d9349842be734e4f9b717` |
| 3 | 16 | 16 | `1459845a770b0233d508e9ad66bb763adf373c07502fdab088063ddd20daa8df` |
| 4 | 16 | 16 | `71afceedc151e3b46dcc1b5579418484112a9cd138b5998291e473bccc48f856` |

The four raw ZIP files were absent from the worker tree at the audited commit. The early failed attempts had deliberately selective extracted files. In attempts 3 and 4 all sixteen members were present. For the following paths the archived log used LF in place of each original CR progress delimiter. Every other separately filed ZIP member matched byte for byte.

| Path below verification | Changed CR bytes | Original SHA-256 | Original Git blob |
|---|---:|---|---|
| `attempt-2/cache.log` | 69 | `2e0274bf215a33ff7c1cc25b12c150b8eacd80adc62947e5a4cd6e8316add943` | `4754f8b5acf931c0347680005710d52de7756f24` |
| `attempt-3/cache.log` | 47 | `b5b57ad2a69c6ef9afd1a93f70f820e58cd096df490c3a239df4f088cca354f8` | `5f50931f88e5a8e29f4b85a9f1a2bd045be75367` |
| `attempt-4/cache.log` | 123 | `fe85f6b90acbf48a723ecd186728bbb7ada25269b814299572498d32e0744f12` | `7b8798287e05a95e5b16d54d59e308b5ef429fdd` |

The saved JSON audit records both blob IDs and SHA-256 values for each mismatched member. The repair payload uses strict UTF-8 decoding of the original log bytes, and carries the untouched ZIPs as base64 Git blob requests with expected object IDs. The local final `CHECKPOINT.md` had not entered the audited worker commit. The worker state, workflow, driver, source and check results cited here were already present.

[Machine-readable audit](archival-audit.json) · [Exact repair inputs](archival-repair-payload.json) · [Workflow run](https://github.com/tharunekam/math-work/actions/runs/47074511164)
