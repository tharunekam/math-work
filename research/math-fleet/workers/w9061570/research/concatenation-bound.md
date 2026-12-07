# Decimal concatenation bound

The five declarations in `ConcatenationBound.lean` compiled in Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. All five axiom closures contain only `propext` and `Quot.sound`. The actual compile and audit commands, clean output and object digest are preserved in `ConcatenationBound-receipt.json`.

`fold_code_lt_width_product` formalizes concatenation for a list of pairs `(block, place_value)`. When each block is smaller than its place value, appending the blocks to a prefix `c` gives a result strictly smaller than `(c+1)` times the product of the place values. The empty list is covered. Using `c+1` retains the actual leading prefix and improves the coarse bound obtained from its entire decimal width.

`factor_block_lt_width` specializes the validity condition to a prime/exponent pair with `p < P` and `e < E`. It proves `p*E+e < P*E`.

`repeated_exponent_width` proves the place-value inequality `E ≤ 10*p^(a-2)` from `2 ≤ p`, the one-digit bound for `a < 10`, and `E ≤ 10*a`. Its proof handles small exponents directly and proves the remaining binary exponential bound by induction.

These lemmas support the existing exact prefix-and-suffix enumeration and the general multiplicative contribution bound. Connecting decimal digit definitions and the original OEIS factor list remains part of the full formal development. The registered existence conjecture is still open.

`exponent_le_twice_power` proves `a ≤ 2*p^(a-2)` for `a ≥ 2` and `p ≥ 2`. `factor_exponent_replacement` then shows that replacing a repeated exponent by two increases the code-to-power ratio, with arbitrary prefix and suffix contributions. The proof reuses the preceding width bound and preserves the entire surrounding code.
