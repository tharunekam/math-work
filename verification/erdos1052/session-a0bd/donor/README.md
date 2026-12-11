# Donor exponent support lemmas

Session `sess-20261211-2244-a0bd` owns the two proof scopes claimed at `31396fbd7dcc3ea494fb962c1a71e697d0e819bd`.

The sources extend the existing `DonorBalance5f75` balance without adding a support-size restriction, excluding the donor prime, or assuming a positive donor exponent. The arithmetic helpers retain attribution to sessions 5f75 and 6070 and their cited sources.

## Mathematical statements

For odd `a`, prime `q ≠ 3`, a finite set of primes `S`, and the original balance

`(2^a + 1) * ∏ p ∈ S, (1 + p) = 2^b * q^j * ∏ p ∈ S, p`,

the new divisor theorem states that every `d ∣ a` is either `1 mod 6`, or is `5 mod 6` and forces both `q mod 3 = 2` and `q ∣ 2^d + 1`. If the donor is not `2 mod 3`, only the first alternative remains.

The second module proves the general arithmetic fact that a common divisor of `2^m + 1` and `2^n + 1` divides three when `m` and `n` are coprime. It applies the multiplicative order of four in `ZMod q`, with no field or unit assumptions. Consequently a prime other than three can divide these binary sums at at most one prime index. Combined with the divisor theorem, all prime divisors of `a` congruent to `5 mod 6` coincide.

## Verification status

The original [hosted run 48894464274](https://github.com/tharunekam/math-work/actions/runs/48894464274), job `150369239513`, **passed** on source commit `8d29182e2f63c4098ea103bbd895420c56a0634f` with exact Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All three strict module compilations and the fresh-import type/axiom audit returned exit code zero. The three source compilations produced empty stdout and stderr. All six named axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

The unchanged 5f75 module compiled in 1.739 seconds, the divisor module in 1.825 seconds, the prime-uniqueness module in 1.601 seconds, and the separate audit in 1.470 seconds. The audit checks five independently stated expected types. No separate `leanchecker` process or registered stock check is claimed.

The exact original 14,547-byte ZIP is preserved at `original-run/artifact.zip`; SHA-256 `03d273f960ba2cdd1e584075a19e6deb8b0146f456910b80ae6193f0afee4fcd` matches GitHub artifact `16578258651`. Its 21 extracted members preserve source bytes, setup pins, exact commands, stdout/stderr, object digests and the successful receipt. `original-run/job.log` preserves the original hosted job transcript. `preflight-review.json` records the independent source review; the final evidence review is recorded separately.

This is research support for the existing donor case. It does not establish the registered support-growth hypothesis, a uniform cofactor bound, or the original Erdős 1052 assertion. It is not an upstream submission and does not claim a stock-checker verdict.
