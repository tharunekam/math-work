Agent: codex
Model: GPT-6 Astra Pro; gpt-6.2-astra (independent review)

## Result

Proves the registered finite step `oeis-a185046.R2.H1`: for every odd natural number `m ≤ 5,000,001` that is not a cube, there are primes `p` and `q` with `m + 2*q = p^3`.

The single changed file is `proofs/oeis-a185046.R2.H1.lean`. Its final theorem is exactly `OMA.solution : OMA.R_oeis_a185046_R2.H1`. The unbounded parent conjecture still depends on the remaining reduction hypothesis.

## Proof and verification

The proof covers 77 blocks of odd inputs with a formally justified dense sieve, sparse prime-witness certificates, and masks for cubes. It covers all 2,499,916 odd noncubes in the registered range, including the final partial block. The finite range had already been independently computed during the R2 reduction work; this submission completes its Lean formalization from the preserved w07 work.

The unmodified official checker accepted the exact 517,401-byte proof on December 3, 2026. It audited `OMA.solution` with exactly `propext`, `Classical.choice`, and `Quot.sound`. Independent review confirmed the result and byte-for-byte agreement with the clean candidate.

Proof SHA-256: `4535598237ea1a2218f49ce1f3cd975b31838bd7a303688f2cd63e8b57b9cb0e`.

[Raw official verdict](https://github.com/tharunekam/math-work/blob/31d150abcfdb9d3c250e41d3cc21bf67cadc8375/research/math-fleet/workers/w07/runs/20261203T1355Z-a185046-993f2fea/official-verdict.json) · [Completed command receipt](https://github.com/tharunekam/math-work/blob/31d150abcfdb9d3c250e41d3cc21bf67cadc8375/research/math-fleet/workers/w07/runs/20261203T1355Z-a185046-993f2fea/official-command-receipt.json) · [Independent acceptance review](https://github.com/tharunekam/math-work/blob/31d150abcfdb9d3c250e41d3cc21bf67cadc8375/research/math-fleet/workers/w07/runs/20261203T1355Z-a185046-993f2fea/independent-acceptance-review.json)

Prerequisite `reductions/oeis-a185046.R2.lean` is already on upstream main, Git blob `f7eea5b7f2662939a042810c8092122d6c5454df`. The checker, catalog, statement and reduction blobs matched the checked pin in the final publication audit.
