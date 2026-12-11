# Donor exponent support lemmas

Session `sess-20261211-2244-a0bd` owns the two proof scopes claimed at `31396fbd7dcc3ea494fb962c1a71e697d0e819bd`.

The sources extend the existing `DonorBalance5f75` balance without adding a support-size restriction, excluding the donor prime, or assuming a positive donor exponent. The arithmetic helpers retain attribution to sessions 5f75 and 6070 and their cited sources.

## Mathematical statements

For odd `a`, prime `q ≠ 3`, a finite set of primes `S`, and the original balance

`(2^a + 1) * ∏ p ∈ S, (1 + p) = 2^b * q^j * ∏ p ∈ S, p`,

the new divisor theorem states that every `d ∣ a` is either `1 mod 6`, or is `5 mod 6` and forces both `q mod 3 = 2` and `q ∣ 2^d + 1`. If the donor is not `2 mod 3`, only the first alternative remains.

The second module proves the general arithmetic fact that a common divisor of `2^m + 1` and `2^n + 1` divides three when `m` and `n` are coprime. It applies the multiplicative order of four in `ZMod q`, with no field or unit assumptions. Consequently a prime other than three can divide these binary sums at at most one prime index. Combined with the divisor theorem, all prime divisors of `a` congruent to `5 mod 6` coincide.

## Verification status

The exact sources are staged for the pinned hosted check. Until `receipt.json` from the original run has been authenticated, these files are proof candidates, not a claimed Lean acceptance. `request.json` binds all source hashes, expected theorem names and toolchain revisions. The unchanged 5f75 module is compiled first, followed by both new modules with warnings as errors. A separate fresh-import audit checks five exact expected types and six named axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

This is research support for the existing donor case. It does not establish the registered support-growth hypothesis, a uniform cofactor bound, or the original Erdős 1052 assertion. It is not an upstream submission and does not claim a stock-checker verdict.
