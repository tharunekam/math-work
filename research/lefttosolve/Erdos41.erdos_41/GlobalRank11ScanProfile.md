# Sparse-mask work in the global rank-eleven refutation

With the first entry fixed at zero and strict deadlines `floor((119 i³−1)/256)`, the exact signed-coefficient recurrence visits 382,277 rows and has no terminal survivor. This count includes the one-element initial row. Profiling the bitset traversal separately from construction of the signed coefficient grid gives the following counts.

| Quantity | Count |
| --- | ---: |
| Rows at depths 1 through 11 | 1, 3, 23, 270, 3,453, 31,565, 138,618, 171,708, 35,971, 665, 0 |
| Occupied one-copy candidate bits tested across all rows | 424,496 |
| Calls to the balanced binary interval scan, including empty intervals | 4,841,275 |
| Nonempty balanced interval calls | 2,653,995 |
| Calls when removing one highest set bit per step, including the terminal empty scan at every row | 806,773 |

Each occupied candidate bit contributes one nonempty call to the sparse scan. Each row contributes one final zero-mask call. Thus 424,496 + 382,277 = 806,773, independent of the order in which candidates are visited. The ratio to the balanced count measures scan calls, not wall time or kernel memory. Both scans use the same one-copy and two-copy collision predicates. The sparse checker is in `FrontierHighestBits.lean` at `339470a556abf195cb0ebbf83c45b37ff71fc2c0`. The large global rank-eleven theorem still requires the full kernel replay.

A separate capacity test discarded a row if the jth smallest candidate individually compatible with the present seed exceeded the deadline j positions ahead. Checking every remaining deadline reduced the number of visited rows to 382,271, saving only six depth-ten leaves. Prefixes declared infeasible by this test at depths 7 through 9 overwhelmingly had no eligible immediate child anyway. The certificate continues with the signed-bit recurrence and highest-set-bit iteration alone.

The profile used exact BigInt arithmetic with the same 12 signed coefficients and ceiling 618. Each insertion first advanced all negative multiplicities 0 through 2 by shifts of 618−x and then advanced positive multiplicities 0 through 3 by shifts of x. The allowed mask was clipped below by the last coordinate and above by the next strict deadline. Every measured node was visited from the zero seed.
