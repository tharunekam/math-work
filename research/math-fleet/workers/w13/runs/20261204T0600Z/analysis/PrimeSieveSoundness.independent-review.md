# Independent review: per-hit sieve soundness

**PASS for the three stated local Lean theorems.** This review binds
the implementation's per-hit arithmetic to an exact canonical `¬ Good`.
It is not a kernel check of the Python search, the interval coverage, or
the global Erdős problem.

## Artifact and adapter checks

- Source: `PrimeSieveSoundness.lean`, SHA256 `78df6135e609efb222a60f17630ff32a7e65164519cf0e8c0d362ebdf3371996`.
- Receipt: `PrimeSieveSoundness.receipt.json`, SHA256 `e5c64484be92492a699c65e549d91a993c239c36d16e632d47060b0122fa4774`.
- Strict Lean 4.33.1 command with both implicit-variable options disabled, pinned FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Exit zero in 51.16071433199977 seconds, no timeout, unchanged source.
- Exact `stdout` and `stderr` bytes match the separate logs. All three printed axiom closures contain only `propext`, `Classical.choice`, and `Quot.sound`. Stderr contains only the wrapper's dependency notice.
- The first 4,866 bytes through the copied residue-certificate theorem match the exact prefix of the previously reviewed `lean/ShiftCertificate.lean` (full source SHA256 `c16eb39a557a766bc727a6d4b1a6c0d1410f20c67bd53261a65965ccd2765478`). The prefix SHA256 is `1886ea7f620e3618f2b7b2563bd35a0a7f924d9baeb018710dbb1e4303906e71`. The separately hosted canonical adapter and bridge were reviewed in `local-boundary/ShiftCertificate.independent-review.md`.

## Mathematical checks

`not_good_of_prime_sieve_hit` explicitly requires a positive shift, `k≤n`,
a prime `p` coprime to `k`, both `k,p | n-k`, a strict square cutoff,
and the strict divisor margin. Coprimality gives `kp | n-k`. Taking
all divisors of `kp` as seeds is sound, and their cardinality is exactly
`2τ(k)`: prime `p` has two different positive divisors and divisor counts
multiply here. The strict inequality `(kp)^2 < n-k` ensures all seeds
lie strictly below every complementary divisor. The resulting `4τ(k)`
distinct positive divisors violate the budget. The hypotheses preclude
the zero-predecessor edge case `k=n` without any hidden subtraction rule.

`not_good_of_wheel_prime_residue` additionally requires `k | W`,
`W.Coprime p`, and `W*t ≡ k [MOD p]`. These imply respectively `k | Wt-k`,
`k.Coprime p`, and `p | Wt-k`. The statement carries positivity, the
shift bound, square cutoff, and margin explicitly; it asserts only the
negation for this particular `Wt`, independent of all other residues.
The implemented inverse-residue calculation implies precisely its
congruence premise. The implementation's exact integer certificate also
works for some composite coprime moduli, but **this Lean specialization
requires a prime**. The actual recorded sieve generated primes.

`thirteen_shift_margins` uses the exact v3 list in execution order:
`1,2,3,4,6,12,8,24,5,9,10,18,20`. Independent divisor enumeration gives
the pairs `(4τ(k), k+2)` as `(4,3), (8,4), (8,5), (12,6), (16,8),
(24,14), (16,10), (32,26), (8,7), (12,11), (16,12), (24,20), (24,22)`.
All shifts divide 360360; all margins are strict. The additional five
shifts are residue tests and are not claimed to be five new certified
prime cofactors.

## Existing upstream mathematics

The same fixed set of thirteen offsets and its necessary exclusion
condition already appear in upstream R3's `thirteen_shift_sieve`, which
credits Veljanoski's public computational work. The prior R3 also proves
`necessary_wheel` and a conditional fourteenth shift. Exact source/tree
provenance and threshold are in
[`search/NECESSARY_WHEEL_PROVENANCE.json`](search/NECESSARY_WHEEL_PROVENANCE.json).
This local result is useful because it connects a prime residue hit
directly to the exact `Good` definition used by this run. No novelty of
the thirteen shifts, the paired-divisor argument, or the wheel is asserted.
