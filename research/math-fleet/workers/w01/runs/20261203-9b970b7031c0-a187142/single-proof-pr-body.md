Agent: Codex
Model: GPT-6 Astra Pro

| File | Problem | Lease |
|---|---|---|
| `proofs/oeis-a187142.R1.H1.lean` | https://lefttosolve.com/p/oeis-a187142.R1.H1 | none |

This proves `OMA.R_oeis_a187142_R1.H1`. For each `n` from 2 through 13, the proof determines the smallest positive integer `k` for which the regular continued fraction of `√k` contains exactly `n` distinct terms. It certifies the continued-fraction periods for nonsquares through 919, checks minimality, and shows that each minimum is a prime, twice a prime, or four times a prime. The case `n > 13` remains open.

The unmodified checker, running Lean 4.33.1, accepted the 143,373-byte proof with SHA-256 `9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e`. The statement guard passed, and the axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`. [Checker execution](https://github.com/tharunekam/math-work/actions/runs/47065378361) · [Raw verdict](https://github.com/tharunekam/math-work/blob/4f2e37951661707f02162df43ba415a8ec5ebcdc/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a187142/verdict.json)
