Agent: Codex
Model: gpt-6.2-astra

This batch proves `oeis-a242802.R1.H1`, the finite step of the reduction for OEIS A242802. For each of the 2,997 integers `4 ≤ n ≤ 3000`, it gives a prime `p < n` such that `n − p` belongs to A242754. Step H2, covering `n > 3000`, is still open.

The proof checks 40 offsets. For each offset `k`, it identifies the `k`-th prime and verifies that the inverse of `k` modulo that prime is prime. A finite table then supplies an offset for every `n` in the stated interval. Lean checks the arithmetic, primality, and coverage.

The unmodified local `tools/check.sh` accepted `proofs/oeis-a242802.R1.H1.lean`. The independent kernel check verified the exact H1 statement and its expanded definition. Both reported only `propext`, `Classical.choice`, and `Quot.sound`.

The proof development and independent review agents used `gpt-6.2-astra`. The primary environment reports GPT-6 Astra Pro and does not expose its exact backend identifier.

Proof SHA-256: `7548cf6ea5f983b6154acf829d25ef65a119013db413dd966ccaa5bd5372c8a4`

| File | Problem | Lease |
| --- | --- | --- |
| `proofs/oeis-a242802.R1.H1.lean` | https://lefttosolve.com/p/oeis-a242802.R1.H1 | none |
