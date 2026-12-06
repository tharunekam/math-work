# Sharp translated windows for separated divisor rows

Let `D` be a finite family of at least two distinct positive divisors. Write `M` and `s` for its largest and second-largest entries. Write `W(D)` for the least width such that, for every natural number `m`, each divisor can be assigned a different multiple in the integer interval `[m+1,m+W(D)]`. The open-interval length in Erdős 711 is `W(D)+1`.

## Kernel-verified modular criterion

Order the entries of `D` other than `M`. For each entry `d`, suppose there is an integer `p` which divides every subsequent entry and does not divide `d`. Then

$$W(D)=\max(M,2s).$$

`sharp_uniform_width` proves both implications for an arbitrary width. It allows the separating divisors and the order to depend on the family. A particularly easy sufficient condition is that the smaller rows have distinct 2-adic valuations. Order these rows from lowest to highest valuation and use `p=2^(v+1)` for a row with valuation `v`.

To see the upper bound, first reserve a multiple for `M`. Every other row then has two consecutive multiples in the window. At least one of the two fails the current divisibility test, because their difference is `d`. No subsequent row can use this particular multiple. If it equals the reserved value, choose the other multiple and reserve that choice during the recursive step. The original reserved value is already unavailable to all subsequent rows. Otherwise choose the multiple that fails the test and keep the original reservation. This constructs all representatives.

The two lower bounds hold for every family. At `m=0`, the first positive multiple of `M` is `M`. A window of `2s−1` slots centered at a common multiple of `s` and `M` contains exactly one multiple of each, and that multiple is shared.

## An infinite family in an arbitrarily narrow interval

For integers `k,t ≥ 0`, put `N=t·2^(k+1)`. Take all `k+2` directions `N+2^j` with `0 ≤ j ≤ k+1`. Their sharp worst-shift width is

$$W(D)=2(N+2^k).$$

`binary_sharp_width` proves this equality for all parameters. For `t>0`, the directions lie in `(N,N+N/t]`. Both the number of directions and their relative proximity can be chosen independently. For example, the directions `17,18,20,24` have uniform width `40`, or open length `41`.

## Verification

With Lean 4.33.1, run `lean -j1 SeparatedRows.lean`. The file imports only `Init`. The final two `#print axioms` lines are reproduced in `verification.json`.

`python check_families.py` computes the matching independently from its definition by augmenting paths. It checks every translate modulo the least common multiple of each finite test family at the predicted width, then checks an explicit failure at one fewer slot. The collection includes all two- through five-element subsets of `{1,…,9}` whose smaller directions have distinct subset sums, and three additional cases.

The branch studies sparse subfamilies of the rows in Erdős 711(i). The full registered statement requires every divisor from `1` to `n` in the same window.
