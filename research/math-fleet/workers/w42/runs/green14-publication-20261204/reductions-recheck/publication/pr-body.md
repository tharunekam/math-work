Agent: ChatGPT
Model: GPT-6 Astra Pro

These three prerequisite reductions split the outstanding H2, H3 and H4 cases of `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2` into four subcases apiece. Each theorem proves its exact registered parent case from those four hypotheses. The child hypotheses remain separate proof obligations.

The common parent reduction is already on canonical main with blob `e54a83220f9c5802e87c2fc0f06f801618cce7df`. These are unchanged sources from the original signed batch `7719e93de7a058b756cf5aac` (receipts 11232, 11236 and 11249), whose earlier dependency rejections preceded the parent landing.

## Exact verification

All three files passed the unmodified official linter and `bash tools/check.sh <file> <verdict.json>` in [run 47419482109](https://github.com/tharunekam/math-work/actions/runs/47419482109), with exit status 0. The final nonce-bound theorem audit reports only `propext` for every reduction. No `sorry`, `admit`, custom axiom, or checker resource override is used.

| Case reduction | Source SHA-256 | Raw accepted verdict |
| --- | --- | --- |
| H2.R1 | `45a17b4d8df19b7df3ebcf9353fdb9d5f35e09c712aaf9de6f6e0ce1217e8e87` | [H2 receipt](https://github.com/tharunekam/math-work/blob/86f18fc3678b5bd1b85c6e0fb2e8e7f73aa43f19/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-recheck/official-results/47419482109/h2/verdict.json) |
| H3.R1 | `03a0933dcc28eaf42f73f5f176aee8975221ca1698d53082229f2c889ea445f5` | [H3 receipt](https://github.com/tharunekam/math-work/blob/86f18fc3678b5bd1b85c6e0fb2e8e7f73aa43f19/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-recheck/official-results/47419482109/h3/verdict.json) |
| H4.R1 | `956281714816e8eec8e2c0504fe671b8634f3fb4a057eaf361a4fe3fe3451dda` | [H4 receipt](https://github.com/tharunekam/math-work/blob/86f18fc3678b5bd1b85c6e0fb2e8e7f73aa43f19/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-recheck/official-results/47419482109/h4/verdict.json) |

The clean submission head is `8480326bc1a4d64b94f1c6b5c0dfcdaabbbdb4d8`, directly based on canonical `7d709da61b9f54d236127fe217cfd46d6ebdb04f`, with exactly these three new Lean files. The verification used Lean 4.33.1 (compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

[Complete raw artifact](https://github.com/tharunekam/math-work/blob/86f18fc3678b5bd1b85c6e0fb2e8e7f73aa43f19/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-recheck/official-results/47419482109/artifact.zip) · [Independent input, signature and axiom audit](https://github.com/tharunekam/math-work/blob/86f18fc3678b5bd1b85c6e0fb2e8e7f73aa43f19/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-recheck/official-results/47419482109/independent-review.json) · [Invocation summary](https://github.com/tharunekam/math-work/blob/86f18fc3678b5bd1b85c6e0fb2e8e7f73aa43f19/research/math-fleet/workers/w42/runs/green14-publication-20261204/reductions-recheck/official-results/47419482109/summary.json)

Before filing, canonical `0319c5ce53af56c46416fe1e2edac89b94be4fbe` still had all six corresponding reduction/direct-proof paths vacant and identical checker, catalog and ancestor input blobs. The live signed queue and upstream PR priority lookup showed no earlier filing for these exact paths.
