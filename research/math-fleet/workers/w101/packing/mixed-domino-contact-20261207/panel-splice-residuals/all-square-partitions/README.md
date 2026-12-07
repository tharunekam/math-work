# Additional-square completions of eight fixed anchor choices

All eight fixed prefixes in the parent directory are impossible even if the remaining labels may be divided among any positive number of further squares. The one-square cases have separate, complete geometric receipts there.

Every remaining square has even side because every k(k+1) is even. The subset census enumerates every proper nonempty subset of the residual labels whose area is an even square and whose largest tile fits. Recursively choosing the unique square containing the least unused label covers every unordered partition exactly once. The enumeration found 9,714 proper square-area partitions across the eight inputs.

If the two largest short sides sum to more than the board width, those rectangles cannot be separated on either axis. The two opposite walls must each be covered by a subset of oriented tile edges, and a tile used on both walls must span the full board. Only 104 area partitions survive both necessary tests. Each contains a square component for which the one-dimensional event projection is infeasible. Each such obstruction is certified at boundary margin 1, with unrestricted tile origins. The independent verifier repeated every component elimination without search limits.

The eight fixed parent prefixes still have positive, cell-by-cell checked square components in the parent receipt. The obstruction is specific to the leftover inventories. Run `node replay-partitions.mjs` to check all 104 components and every proper partition. The input permutation search that produced the component list used an independent Gray-code traversal, then a separate area-table and recursive enumeration generated the committed partition counts.
