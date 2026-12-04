# Exact residual certificates for A154404

The registered count uses three finite index sets. Its prime variable ranges from zero through the input $n$, the Fibonacci index from two through $n+1$, and the Catalan index from one through $n$. These lower endpoints include each summand value one exactly once. The historical statement PR adds a single source file. Its reconstructed bytes have Git blob `0272067ceb5dbe22f40398c65439db9d639994f3`. At upstream main `06aba570bea79dbb50e34f20b17c565cefaf6207`, the most recent commit touching that source was the same original statement commit. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/06aba570bea79dbb50e34f20b17c565cefaf6207/statements/oeis-a154404.lean) · [Statement PR](https://github.com/lefttosolve2/open-math-agents/pull/22786)

`ResidualCertificate.lean` eliminates the prime variable from this count. For a Fibonacci index $s$ and Catalan index $t$, the residual is the natural-number subtraction $r=n-(F_s+C_t)$. It is ineligible whenever it is below three or it has a divisor $d$ satisfying $2\le d<r$. This strict inequality preserves the possibility that the residual is itself one of the primes used to screen it.

Put $L=\lfloor\log_2 n\rfloor$, as implemented by `Nat.log 2 n`. The helper uses $2^k\le F_{2k+2}$ and $2^k\le C_{k+1}$ to restrict the two index ranges to

* $2\le s\le\min(n+1,2L+3)$
* $1\le t\le\min(n,L+1)$.

For Catalan growth, the two endpoint terms of the Catalan convolution are distinct once its index is positive, and each contributes the preceding Catalan value. Fibonacci growth follows by applying the recurrence twice and using monotonicity. The equivalence `a_zero_iff_certificate` connects an exhaustive certificate on this rectangle to the exact equality `a n = 0`. A concrete $n>4$ with a certificate would disprove the registered conjecture. This packet contains the certificate framework and no such witness.

## Kernel check

The only direct helper import is `OMAStatements.S_oeis_a154404`. The registered module imports `Mathlib`. The compiler is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; the runner checks Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the full dependency manifest digest, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

With that checkout and its dependency cache available, run

```sh
python3 check_kernel.py --formal /path/to/formal-conjectures --results /path/to/fresh-results
```

The runner stages the exact original statement at its canonical module path, compiles the helper against it, and records Lean's axiom reports for all ten named theorems. An available source is a candidate until the runner exits successfully and its raw logs and receipts are inspected. The full-proof intake remains contingent on a concrete proof of the root or its negation.

## Full-target checking

For a future full submission, place the public proof under `proofs/oeis-a154404.lean` with its first import `OMAStatements.S_oeis_a154404`. A negative answer must expose `theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a154404.main) := ...`. A positive answer must expose `theorem OMA.solution : type_of% @OMA.S_oeis_a154404.main := ...`. Stage any needed helper declarations inside the allowed submission file. Reconcile prior filings before publication.

The archived general verification driver uses eleven trusted upstream inputs: `tools/check.sh`, `tools/lint.py`, `tools/oma_stage.lean`, `tools/oma_audit.lean`, `tools/proof_checkout.py`, `tools/large_proofs.txt`, `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, and `data/placeholders.json`. Bind them to the selected immutable checker checkout and run its unmodified commands.

```sh
python3 -I tools/lint.py proofs/oeis-a154404.lean data/catalog.json
bash tools/check.sh proofs/oeis-a154404.lean /absolute/path/to/verdict.json
```
