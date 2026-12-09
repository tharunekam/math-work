# Native cardinality certificates for the original 859 triples

These modules certify the **least number of original stock families** needed in each finite window. The common universe is the ordered array of 859 Type I triples embedded in the accepted registered source.

- `SierpinskiMinimum.exact_stock_cover` gives an explicitly indexed cover of length 649 and proves that every covering list of valid stock indices has length at least 649 on `10^15 < p ≤ 10^17`.
- `SierpinskiCompleteMinimum.exact_stock_cover` gives the corresponding optimum 653 on `1 < p ≤ 10^17`.

For each lower bound, fourteen finite kernel checks enumerate every admissible stock family on the dual packing. A list-erasure injection proves the universal cardinality inequality, including for covering lists that contain repeated indices. For each upper bound, independently regenerated perfect hashes select among the finite family indices after the CRT bitmaps and three congruence screens. The explicit 653-family bank extends the 649-family bank by four entries.

The original checker pin is Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The upper modules import the registered finite reduction under the upstream staging convention. The working native runs are [649-family lower bound](https://github.com/tharunekam/math-work/actions/runs/48215619019), [649-family exact theorem](https://github.com/tharunekam/math-work/actions/runs/48216187625) and [653-family exact theorem](https://github.com/tharunekam/math-work/actions/runs/48217709804).

The neighboring source directory contains the independent numeric certificates and replays. The separate unrestricted width problem permits additional triples and is discussed in the sibling `optimal-width` directory.
