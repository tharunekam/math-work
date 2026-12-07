# A kernel certificate for the 45-site coverage statement

The proof candidate addresses the exact H1 in the catalogue reduction at 72e5412434e5918d8290e3f7976a9788a90cfd25. The proposed target belongs to the existing Erdos142 lower-bound reduction chain. Its 2,892 catalogue entries, physical site convention and predecessor credits come from that reduction.

## Projection and completeness

An assignment on 45 sites gives two binary words on 23 even sites and 22 odd sites. An even-step progression is internal to one of these words. The Lean function `build` enumerates all internally eligible words of an exact population in a compressed binary tree. In its exclusion branch the chosen word stays fixed. In its inclusion branch a newly completed progression permits pruning. It also prunes when the required total exceeds the remaining room or is already exceeded. The theorem `build_entry` proves by induction that every eligible assignment has a row in this tree. The two cardinality checks exclude weights above 14 and 13 on the respective sides. Their sum 23 leaves five orientations.

For a fixed eligible word on one side, every odd-step progression places two sites on that side and two on the opposite side. Each opposite word has a row index. For each site, one nonnegative integer represents all row indices whose word occupies that site. The bitwise intersection of two site columns represents rows occupying both. If the fixed word occupies its two sites, the checker removes this intersection. `survivor_at` proves the bit of an actual progression-free board stays set. `inspect_at` follows each retained bit through the word tree to the original parent list. The five checks then imply the stated physical word belongs to that list.

| Even population | Odd population | Fixed words | Variable words | Survivors |
|---:|---:|---:|---:|---:|
| 10 | 13 | 210 | 194,113 | 106 |
| 11 | 12 | 4,253 | 77,559 | 866 |
| 12 | 11 | 15,584 | 28,900 | 1,466 |
| 13 | 10 | 1,186 | 90,128 | 432 |
| 14 | 9 | 12 | 155,892 | 22 |

The direct replay uses the same low-bit-first traversal, branch order, 45 physical sites and progression order as the candidate. It visits 6,036,309 internal-family states and applies 742,231 active exclusions. The independent grouped calculation scans each internal half in increasing word order. Combining equal guards reduces its number of active intersections to 438,620. Both compare actual physical words against the registered parent list. Run `node verify-packed.cjs` to perform both replays. The separate parity-clique and three-residue searches in `verify.cjs` also check the same 2,892 words.

The Lean candidate uses kernel reduction for its numeric certificates. Numerical replay does not itself establish a stock verdict. The proof uses the parent’s exact statement and the same audited physical-interval convention as its H2 companion.
