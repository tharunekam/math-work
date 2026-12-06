# Vega16 support cases covered by the ten-class theorem

The existing W160 table contains 59 homomorphisms from induced supports in the 16-vertex Vega graph into the 17-edge ten-class graph. Applying the independently replayed ten-class theorem discharges the table’s earlier mathematical condition. It gives the mask-and-pivot conclusion of the registered heavy case for 920 additional support patterns, grouped by the number of positive vertex weights.

| Positive vertices | Additional supports |
| --- | ---: |
| 10 | 129 |
| 11 | 342 |
| 12 | 313 |
| 13 | 120 |
| 14 | 16 |

Of the 25,500 masks meeting the original coarse support conditions, the first two historical tables cover 22,920 and 893 respectively. All three tables leave 767 masks outside this enumeration. These are counts of masks. Further inequalities on the real weights can restrict feasibility. The 16-vertex registered problem also permits weights whose supports are outside these maps.

For a support homomorphism $f$, push forward the source weights by summing on each fiber. An independent set in the target has an independent preimage on the positive support, so its pushed weight is at most $2/5$. For a sparse half of the pushed weights, distribute its mass on each positive fiber in proportion to the original vertex weights. This preserves total half mass and feasibility. Every edge between two positive source fibers maps to a target edge, so its ordered energy is bounded by the original target-half energy. Apply the existing weighted mask-and-pivot rounding theorem.

The 59 homomorphisms and the initial support classification are the original W160 owner’s work at `960e5345d8fdb1bd7d7ca50cd8c80d73c1876caa`. The new independent checker scanned all 65,536 masks and all 15,104 ordered vertex pairs across the 59 maps. It matched all 3,196 nonvacuous directed edge images. Each row in `cases.json` records a new support and the first valid historical map index. The graph and the table are reproduced from their original Git objects. Run `node verify.mjs HISTORICAL_CHECKOUT` to compare every row.

`TenSupportHom.lean` reuses the proportional-lifting theorem in `SupportLift.lean` and rounding in `W160Mask.lean`. `TenSupportTable.lean` encodes the original 59 witnesses and checks their edge implications. `RegisteredSupport920.lean` directly applies the ten-class theorem to the table. These are Lean source candidates. An end-to-end native verdict for this composition is pending. The 2024 Vega-graph results of Bispo, Mendonça, Mota, and Parente are credited in the existing `ten/literature/prior-results.md`.
