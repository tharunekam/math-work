# Reserved successor capacity for the exponent-seven search

Recorded at 2026-12-04T20:46:00.847907+00:00.

## Status

`SevenReservedCore.lean` is verified under the exact upstream Lean 4.33.1 toolchain, with warnings treated as errors. Both declarations were axiom-audited and use only `propext`, `Classical.choice`, and `Quot.sound`. Its SHA256 is `d670d21887d230fce71846ed04bb54a1e8ceaec605f2b402d89ad0ab2c0af42f`; full commands and stdout are in `SevenReservedCore.receipt.json`.

`SevenReservedTail.lean` is a complete draft awaiting compilation against the parent-owned `SevenHigh` module. Its current SHA256 is `c783d25cddd87d7549d3ad82a946f32353e2fcf52cfc3e52287874dca2085d1b`. No completed compilation or exact-target solution is claimed for this draft. Independent source reviews by the parent and fleet audit find the mathematical hypotheses sufficient.

## Exact statement and purpose

Write `c = ledgerLeft X`, `f(q) = (q+1)/(q-1)`, and `R = 2097153`. When the prefix `X` contains no prime congruent to 2 modulo 3 and 1 modulo 2097152, the exact exponent-seven root condition provides either a future such prime, or a total successor product not divisible by `3^7`.

For any finite set `B` of primes from `P`, disjoint from the prefix, each satisfying `3 ∣ q+1`, the extension proves either `B.card+1 ≤ c`, or there is a distinguished `r ∈ B` with `r ≥ R` and `B.card ≤ c`. In the future-prime case, if the witness does not belong to `B`, inserting it into `B` consumes one additional factor of 3. If it belongs to `B`, its large size supplies the improved factor. In the branch excluding `3^7`, cancelling one factor of 3 yields the same reserved capacity. No forest membership assumption about the witness is needed.

Consequently, if every element of `B` is at least `w3 ≥ 2`,

`∏ q ∈ B, f(q) ≤ f(w3)^(c-1) * f(max w3 R)`.

The finite-product lemma treats both alternatives uniformly. Its hypotheses already exclude impossible zero-capacity cases; it does not assume a positive capacity separately.

## Integration boundary

The draft imports `SevenHigh` and the frozen `SevenReservedCore`; it does not change either file. Its only use of the accepted ancestor beyond `SevenHigh` is the elementary monotonicity/nonnegativity API `B_anti` and `B_nonneg`. It uses `Ctx.root`, `Ctx.led`, the prefix inclusion/nodup parts of `St`, and `prod_mul_dvd`.

In `SevenHigh.root_weight_envelope`, the existing three-bottom set supplies precisely the subset, disjointness, successor divisibility, and lower-bound hypotheses. Replacing its `hprodB` with `reserved_path_product` gives the sharper factor above; anchor and Mersenne factors are unchanged. The executable class-weight list and its soundness theorem must reflect the same factor. The parent owns that integration.

## Remaining verification

Compile `SevenHigh` against the newly checked accepted ancestor, then compile the extension with `-DwarningAsError=true`, and run `SevenReservedTailAudit.lean` to record every declaration's axiom set. Final submission must inline development modules in accordance with the canonical checker import rules. This local extension alone supplies neither the finite search certificate nor the exact target theorem.
