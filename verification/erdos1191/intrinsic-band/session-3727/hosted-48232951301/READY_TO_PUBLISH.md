# READY_TO_PUBLISH — Erdős 1191(i) exact two-file stock receipt

**Existing filing:** [upstream PR #234766](https://github.com/lefttosolve2/open-math-agents/pull/234766). Do not create a duplicate PR: the PR head already contains both exact source blobs checked by run 48232951301.

## Accepted per-file verdicts

The unmodified stock checker in [run 48232951301](https://github.com/tharunekam/math-work/actions/runs/48232951301) returned exit 0 and `accepted` for both files.

| Registered file | Git blob | SHA-256 | Exact checker target |
|---|---|---|---|
| `reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1.lean` | `a3c9d3e6b8bda0f07339b28d31de5ce654f27c91` | `fe72a713d0a8b7130f1085b738fd6e39522a9328ee13c50a2ab8302e1262b12e` | `OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H2_R1.main` |
| `proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1.H1.lean` | `47b69ca140d87750d08239a6904cc31b689f7f1e` | `ccf499ef618e29433223c50e7f02751305952940eaf734979e9b9e8ba66413f7` | `OMA.solution` |

Both verdicts have no errors and use only `propext`, `Classical.choice`, and `Quot.sound`.

## Pinned inputs

- Clean upstream base: `b2c995df8c976d6547ef73cc29ae9393ee88be41`
- Clean tree: `3385d80b20080c150e99d6c30c04c3c5c59e171d`
- Lean 4.33.1: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`
- FormalConjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Checker: `811104a5e4640936c6756b6af84cebb84c13f9bc`
- Linter: `1de1860775096b64aa201a05483e73a5b8309d61`
- Registered parent prerequisite is present on canonical `main`, exact Git blob `29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f`.

The two source blobs at PR #234766 were fetched from `refs/pull/234766/head` and matched the checker receipt's Git blob IDs exactly. The prerequisite fetched from canonical `main` matched the pinned parent blob.

## Exact receipt

[Full per-file receipt and verdict metadata](https://github.com/tharunekam/math-work/blob/5f7679eb044c7a8da053e9f0dba561769eba193b/verification/erdos1191/intrinsic-band/session-3727/hosted-48232951301/receipt.json)

Artifact ID `16313323799`; downloaded ZIP SHA-256 independently recomputed as `67052d8500ec309d90205ab5ff95ce367f76b2995eaa898d7921363c56a7f7f`, matching GitHub artifact metadata.

## Publication limitation and scope

The existing PR #234766 already contains the exact accepted files. Attempts to append this supplemental receipt to the PR body or as a PR comment were denied with GitHub API 403 (`Resource not accessible by integration`). No retry was made and no duplicate PR was opened. This packet preserves the exact receipt for the existing PR owner/reviewer.

This acceptance covers the conditional reduction H2.R1 and its H1 child only. The bounded-positive-means H2 and parent Erdős 1191(i) remain open. Preserve the original w9061606 mathematical credit and the existing filing attribution.
