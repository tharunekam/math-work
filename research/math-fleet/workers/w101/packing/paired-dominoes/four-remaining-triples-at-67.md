# Four remaining configurations with 67 oblongs and one separated pair

Of the nine three-square tuples left by `one-pair-at-67-dimensions.json`, the following four remain after additional complete geometry checks. The entries are the normalized sides of the two ordinary squares, followed by that of the exceptional square:

| Ordinary squares | Exceptional square | Area-compatible exceptional inventories of order at most 10 |
| --- | ---: | ---: |
| 78, 112 | 87 | 32,901 |
| 72, 102 | 103 | 29,183 |
| 66, 104 | 105 | 23,907 |
| 76, 90 | 111 | 9,335 |

All four require at least eleven scales on each ordinary square. The complete scale-32 atlas has no small square at any of their ordinary sides, and the scale-33 extension found no further small squares. Its complete native output and checked positive control are at `8b8e39cee7df0effed9b77860d4ea320bbc01c2c`. Thus at most ten scales remain for the exceptional square. The table gives 95,326 inventories in all.

The exceptional side 49 was exhausted with its allowed count in the earlier four-board search. For `(102,112,57)`, two ordinary squares of order at least eleven again leave at most ten ordinary scales. Every one of the 277 exceptional inventories was excluded by a raw-coordinate or necessary normalized-square search. The combined searches took 5,757,846 nodes.

For ordinary side 42 the area and small-square atlas left nine inventories, and for side 50 they left 266. Each of the 275 exhausted without a placement. For side 36 the unique remaining inventory is {1,2,3,4,7,8,9,10,18}. The stored positive placement independently occupies all 1,296 cells once. With the 36-square fixed and exceptional side 95, 660 allocations of the other scales satisfy area, fit, and the minimum 126-square order. On the other ordinary square, coloring vertical stripes and then horizontal stripes shows that its odd scales must admit a signed sum of zero. Every odd scale contributes to exactly one axis, with signed magnitude twice its scale. The two vanishing axis sums give the test. This eliminates 284 allocations. All 376 survivors were then geometrically excluded, including four by exhausting the ordinary 126-square itself.

The replay is `node replay-small-boards-at-67.mjs`. The two native scale-33 files and original signed atlas are inputs. The four remaining tuples are open here.
