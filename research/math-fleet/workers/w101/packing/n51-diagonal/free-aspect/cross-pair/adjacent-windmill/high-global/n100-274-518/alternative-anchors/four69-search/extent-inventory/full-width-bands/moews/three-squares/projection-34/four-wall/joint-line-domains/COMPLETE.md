# The 34-oblong complement of the 350- and 282-square inventories

The first boards use masks `391a985033002314062421c60` and `44abc8e450083019d639f`, with bit zero designating label 1. Their complement has 34 oblongs with total area 141,376. Complete finite enumeration excludes a 376-square packing for this label set. The earlier exact calculation in `../../optional-square-exclusion.json` excludes alternative decompositions of the residual into positive even squares. Consequently this pair of anchors cannot extend to a square partition of the first 100 oblongs.

The coefficient of degree 376 in the product of the factors (1 + x^k + x^(k+1)) counts 25,431,967 oriented wall inventories. Successive necessary tests retain 35,410, 5,045, 1,396 and finally 310. Every unresolved search remains a candidate. The graph on the 310 surviving inventories has 8,987 compatible opposite-wall pairs and 126,264 canonical four-wall frames. The four directed event tests leave 14,036 frames.

| Interior tiles | Frames | Ordered perimeters | Initial corner nodes | Deeper cases | Deeper nodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 17 | 165 | 72 | 48 | 0 | 0 |
| 18 | 3,753 | 59,400 | 280,580 | 0 | 0 |
| 19 | 8,945 | 78,836 | 808,628 | 52 | 162,172 |
| 20 | 1,173 | 133,568 | 625,408 | 80 | 139,698 |

For each ordered perimeter, `line-domains.mjs` computes the possible origins of each tile on each residual row and column using distinct-label subset sums. The two axes must agree on each tile's physical placement. On every remaining domain the search chooses an exposed empty corner and tries all tiles and orientations able to fill it. The original per-frame receipts record each limit. All 132 deeper cases have explicit exhausted results. Zero terminal cases remain.

`verify-complete.mjs` checks the original anchor masks, wall coefficient, face lengths and corner compatibility. It independently enumerates the graph for the retained opposite-wall pairs and verifies the identities of every terminal frame and previously capped case against the original receipts. `frame-ordinals.b64` encodes each quadruple as four low bytes and a byte holding the four high bits in the same order, least significant first. A separate implementation checked all 14,036 frames chronologically, independently rejecting 1704 with at most 225 nodes per direction. The full search includes every retained case.

This computational exclusion leaves two other 38-oblong alternatives and the registered original problem open. A Lean kernel certificate for the exclusion is outstanding.
