# Precise corner-admissibility obligations

## Scope established by the actual input generators

The pinned release is lania980's 495a5e2f373c278093b098f5fce14fea72b1bca0, preserved in math-work at d29d7f9d190fbd19a99c676c38194ee0cb184cfe under research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937.

This review freshly regenerated all four inputs below from the exact saved source bytes and matched every published CNF SHA-256. It checked every included tile has five legal board cells, includes every legal tile meeting the required regions, and keeps the full footprint for collision clauses. No new solver run, RUP replay or Lean compilation is claimed.

| Input | Variables | Original clauses | Historical retained RUP additions | Geometric scope |
|---|---:|---:|---:|---|
| depth12 | 2,820 | 76,496 | 10,415 | Two top 12×17 strips each have at most two holes; the intervening 12 cells are unrestricted. |
| A0 | 10,661 | 230,265 | 138,536 | Four corner caps (2,3,3,3), NW fixed to prior P0; cross unrestricted. |
| A2 | 10,661 | 230,265 | 174,171 | Four corner caps (2,3,3,3), NW fixed to prior P2; cross unrestricted. |
| B | 9,353 | 226,044 | 156,369 | Four corner caps (2,3,4,2), no SW four-hole catalog; cross unrestricted. |

The prior published theorem states the corner-total bound for arbitrary packings, with no central-cross hole premise. This scope agrees with the actual source: depth12's middle-column cap equals its size, so it adds no counter; A0/A2/B call problem(..., kind='free'), omit only the four tiles wholly inside the cross, and enforce collisions on every retained tile's complete footprint. A future Lean interpretation may therefore prove unconditional bounds. The new supporting theorem below also provides an explicit exact-fifteen-hole application for the final target.

Primary preserved sources: [proof explanation](https://github.com/tharunekam/math-work/blob/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937/Proof.zh.md), [exact-cover generator](https://github.com/tharunekam/math-work/blob/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937/prior_model.py), [joint generator](https://github.com/tharunekam/math-work/blob/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937/system_geometry.py), and [historical replay receipt](https://github.com/tharunekam/math-work/blob/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/remaining-lemmas-replay-receipt.json).

## Smallest next certificate: depth12

A physical packing whose NW and NE corners each have at most two holes restricts to the two top twelve-row strips with the same upper bounds. The middle-column group has twelve cells and cap twelve, hence is unrestricted. All placements meeting the required top 12×35 region are included, with complete five-cell footprints.

The exact numeric interface is:

- Tile variables: 1..1584.
- Hole variables: 1585..2004.
- Counter variables: 2005..2820.
- Incidence rows: one-based 1..74464.
- Two cap-two counter blocks: one-based 74465..76496, 1,016 rows each.
- The suffix was independently reconstructed from the two sequential-counter schemas and matched clause-for-clause.

The missing Lean obligations are a physical valuation of every actual depth12 input row under these two corner upper bounds, and a concrete Impossible depth12DB 76496 theorem for its exact positive-RUP certificate. Individual corner lower bounds of two then turn an adjacent sum below five into the forbidden two-and-two case. Whole-board D4 transforms transport the north-edge result to every adjacent pair.

This is the next smallest missing geometric certificate among these four. It has no catalog selector clauses or fixed two-hole pattern units.

## New finite reduction for the twelve-corner-hole bound

LowCornerBudgetReview.lean imports the accepted PhysicalBudgetNormalization35Review interface and adds five prepared theorems:

1. Every coordinate is below six when all four are at least two and their sum is at most eleven.
2. A pure Lean kernel decision covers all 6^4 bounded tuples and the actual eight D4 actions.
3. The finite result lifts to all natural-number budgets.
4. The D4 witness is implemented by a real packing-preserving transform, with equal tile and hole counts.
5. The same transform preserves an explicit exact-fifteen-hole hypothesis.

With the four individual lower bounds, the four adjacent-sum lower bounds and corner total at most eleven, the result is either A=(2,3,3,3), or B with NW=SE=2, NE=3 and SW≤4. The independent arithmetic sanity check found ten directed vectors and three orbits, represented by (2,3,3,2), (2,3,3,3), and (2,3,4,2). In particular the total-ten case is included; the reduction does not silently assume total eleven.

This source has passed the inherited source-policy scan and its exact five-theorem/print inventory. It remains uncompiled. It does not assert any physical lower bound or any finite refutation.

## Exact two-hole ordering at the A0/A2 boundary

The prior endpoint.py orders its patterns as P0, P1, P2, P3. The accepted CornerBlockerReview.twoHolePatterns orders them as P1, P0, P2, P3.

| Prior fixed case | Physical hole set | Accepted doublePattern index |
|---|---|---:|
| A0 / P0 | {(2,3),(3,0)} | 1 |
| A2 / P2 | {(0,0),(0,2)} | 2 |

Transpose swaps the first two patterns and the last two patterns. Because the A budget has equal NE and SW counts, transposing an A-family preserves its budget. The eventual pattern-normalization bridge must use the actual table order above. No change is needed in the current small-catalog classification, which quantifies over all four entries.

The B input constrains SW only by an upper bound of four. It must not acquire an invented complete four-hole catalog premise.

## Remaining proof and publication boundary

After the depth12 bound and catalog classification are connected, the finite reduction narrows a counterexample to the A0/A2/B certificate obligations. Their larger concrete traces and all catalog-selector/fixed-pattern semantics must still be checked in Lean. External historical replay is not a substitute for those obligations.

The full exact-fifteen-hole target also needs the strengthened C3333 case and the other 39 admissible budget orbits. No official acceptance, publisher marker, lease release, or upstream claim is appropriate for this supporting packet.
