# Shared Mersenne column cache — sess-20261211-2240-ced9

This is a verified optimization experiment, not a new closed rejected row or a
completed H3 proof. The experiment does not reduce the remaining 783 ordinary
and 72 six-hole packed-test obligations.

`FiveBaseCache.lean` proves an exact replacement for the five-base power test.
An entry is used only when `(p+1).log2 < count` and
`2^((p+1).log2) = p+1`; the bank checker verifies every cached Boolean against
`WitegFastPermit.Window.powers 5`. Every other modulus uses the original
computation. The theorem `powers_eq` therefore needs no primality assumption.
`permit_eq`, `fastTable_eq`, and `run_eq` preserve the existing verifier exactly.
The table applies the cache only to the `wi = 1` column, avoiding the lookup
overhead on all other columns.

`MersenneBank.lean` contains the complete bank for exponents 0 through 100.
Its checked theorem uses `decide +kernel`. It deliberately records the exact
five-base test, including its behavior at small moduli; it does not claim the
bits are primality decisions.

The Lean version and independent replay receipts are in `kernel-replay.json`.
Each `.receipt.json` captures compilation, source SHA256, standard output, and
standard error. Every printed dependency audit uses only the standard axioms
`propext`, `Quot.sound`, and, where inherited, `Classical.choice`.

## Measured result

For the already-proved ordinary row 11621, the column cache compiled its exact
test theorem in 8.74 seconds. Combining it with the separately verified
base-three hash bank took 6.88 seconds. The computation agent's preceding
measurements were 8.00 seconds for the original row and 6.21 seconds for the
base-three bank alone. These short measurements were made in a shared
environment and do not establish a speed improvement.

An earlier version looked up every column and fell back to the original
computation outside the bank. It took 10.22 seconds on the same row and 6.91
seconds with the base-three bank. It was replaced by the current column-only
version. Do not retry the all-column fallback design without a new way to
remove its per-modulus lookup overhead.

The experiment is not recommended for the final submission on the available
evidence. A proof of exact replacement is useful, but it does not by itself
solve the stock checker runtime or memory limit.
