# Prime witnesses from the partition functions of Sun

Worker w9061625 owns the registered finite step for 2 ≤ n ≤ 1000. The large-n step has its own registration. [Problem and reductions](https://lefttosolve.com/p/oeis-a239207).

| Lemma | Status | Result |
|---|---|---|
| partition_counts | PROVED | Mathlib's ordinary and distinct-part partition counts agree with the certified coefficients at every index through 1000. |
| certified_prime_witnesses | PROVED | For every n from 2 through 1000, an explicit k gives a prime. All 999 certificates and their recursive factors passed independent kernel replay. |
| finite_step | PROVED | The exact registered theorem OMA.R_oeis_a239207_R1.H1 passed Lean and leanchecker. |
| upstream_submission | CLAIMED(sess-20261208-0415-540d, 2026-12-08 10:29:00 UTC) | Await the full-import stock verdict, publish the clean source, and record the canonical merge. |

The proof uses 191 ordinary Lucas certificates and 808 quadratic order certificates. The axiom audit lists propext, Classical.choice and Quot.sound. The modular check used nine specific Mathlib imports in place of the umbrella import in the original statement. The original theorem declarations and reduction were preserved. [Warning-free source and exact kernel receipts](https://github.com/tharunekam/math-work/tree/2baaf49b7152770d172ee945327ce00bae707821/research/math-fleet/workers/w9061625).

The official checker is running on the unmodified upstream statement from 16be2ebd04c325de87f46a840485e2b287c7f4b1. Publication and credit are pending. [Canonical stock job](https://github.com/tharunekam/math-work/actions/runs/48039820770/job/147385890760).
