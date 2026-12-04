# Reserved successor capacity for the exponent-seven search

Recorded at 2026-12-04T20:46:00.847907+00:00.

## Status

`SevenReservedCore.lean` is verified under the exact upstream Lean 4.33.1 toolchain, with warnings treated as errors. Both declarations were axiom-audited and use only `propext`, `Classical.choice`, and `Quot.sound`. Its SHA256 is `d670d21887d230fce71846ed04bb54a1e8ceaec605f2b402d89ad0ab2c0af42f`; full commands and stdout are in `SevenReservedCore.receipt.json`.

`SevenReservedTail.lean` is now verified under the exact upstream Lean 4.33.1 toolchain, with warnings as errors and both implicit-variable options disabled. The successful run exited zero in 420.314 seconds, with peak RSS 3,291,536 KiB. Its in-process recursive audit of `reserved_path_product` reports exactly `propext`, `Classical.choice`, and `Quot.sound`, covering all six public lemmas, the private remainder lemma, and the frozen product core it uses. No `sorry`, `admit`, or custom axiom is present in the source.

The frozen source SHA256 is `fed4c0cd3612295d91c830c2b6c022a65ec95a485025222d5ca7a966fed17dfb`. The full receipt is `SevenReservedTail.receipt.json`, SHA256 `99ae57a41fc39b162adc321fab68e30e162da90346e81d53c2ce3716256a7821`. Earlier unsuccessful attempts remain in that receipt and are not counted as verification. The recorded Git head is the local checkout head; the parent records the subsequent durable worker-branch checkpoint separately.


## Exact statement and purpose

Write `c = ledgerLeft X`, `f(q) = (q+1)/(q-1)`, and `R = 2097153`. When the prefix `X` contains no prime congruent to 2 modulo 3 and 1 modulo 2097152, the exact exponent-seven root condition provides either a future such prime, or a total successor product not divisible by `3^7`.

For any finite set `B` of primes from `P`, disjoint from the prefix, each satisfying `3 ∣ q+1`, the extension proves either `B.card+1 ≤ c`, or there is a distinguished `r ∈ B` with `r ≥ R` and `B.card ≤ c`. In the future-prime case, if the witness does not belong to `B`, inserting it into `B` consumes one additional factor of 3. If it belongs to `B`, its large size supplies the improved factor. In the branch excluding `3^7`, cancelling one factor of 3 yields the same reserved capacity. No forest membership assumption about the witness is needed.

Consequently, if every element of `B` is at least `w3 ≥ 2`,

`∏ q ∈ B, f(q) ≤ f(w3)^(c-1) * f(max w3 R)`.

The finite-product lemma treats both alternatives uniformly. Its hypotheses already exclude impossible zero-capacity cases; it does not assume a positive capacity separately.

## Integration boundary

The draft imports `SevenHigh` and the frozen `SevenReservedCore`; it does not change either file. Its only use of the accepted ancestor beyond `SevenHigh` is the elementary monotonicity/nonnegativity API `B_anti` and `B_nonneg`. It uses `Ctx.root`, `Ctx.led`, the prefix inclusion/nodup parts of `St`, and `prod_mul_dvd`.

In `SevenHigh.root_weight_envelope`, the existing three-bottom set supplies precisely the subset, disjointness, successor divisibility, and lower-bound hypotheses. Replacing its `hprodB` with `reserved_path_product` gives the sharper factor above; anchor and Mersenne factors are unchanged. The executable class-weight list and its soundness theorem must reflect the same factor. The parent owns that integration.

## Integration verification

The baseline `SevenHigh` has compiled. The extension was checked with `-DwarningAsError=true` and both implicit-variable options disabled, with the recursive axiom print included in that same compilation. Prior failures are retained in `SevenReservedTail.receipt.json`: missing dependency search path, arithmetic heartbeat exhaustion, one bounded timeout, and a redundant tactic after a rewrite had already closed its goal. All arithmetic calls now have minimal local contexts; the large-residue bound uses a direct generic remainder argument. The final exit-zero entry is the successful verification; axiom output from earlier failed checks is diagnostic only. Final submission must inline development modules in accordance with the canonical checker import rules. This local extension alone supplies neither the finite search certificate nor the exact target theorem.
