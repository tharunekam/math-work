# Physical cross-check of every candidate quadrangle

The independent plane-first generator and the original fourth-point generator return the same projective candidates in every pointed case. The comparison matched all four marked rays and all nine ordinary rays within each plane, after normalizing and sorting them. It also matched the complete new-heavy ray lists at the 663 pivots, alongside the 40 omission masks and unpointed heavy lists.

| Item | Result |
| --- | ---: |
| Omission assignments | 40 |
| Pointed cases | 663 |
| Physically identical candidate quadrangles | 659,217 |
| Marked and ordinary point entries compared | 8,569,821 |
| Discrepancies | 0 |

The original generator is the source at commit `cf2bd2891bcb2492d54da9794065aec883dcab72`. Run `node compare-physical-quadrangles.mjs` from this folder with both source files in their repository locations. The comparison executes only their geometric definitions and does not invoke either covering search. The independent pivot-free certificate uses only `verify-ten-plane-board.mjs` and `pivot-free-board.json`; it does not generate any candidate pivots or load a pointed receipt.
