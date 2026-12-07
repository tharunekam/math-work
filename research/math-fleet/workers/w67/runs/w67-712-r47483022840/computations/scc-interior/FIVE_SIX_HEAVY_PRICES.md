# Heavy-vertex dual prices on five-by-six supports

Use FIVE_SIX_CAPACITY_FRONTIER.md and HEAVY_OWNER_PAIRS.md, together with the prior stronger HEAVY_PAIRS_AND_DIRECTIONS.md. At least one side has at most one atom above 1/2; both sides have at most one above 3/4. Thus two regimes suffice: on one side all weights but a chosen exception are bounded by 1/2, on the other by 3/4, or vice versa. In all cases the exception still has weight at most one. Iterate all choices of exception on each side.

For fixed signatures and exception, constrain each marked outgoing row to be at most one and **all** unmarked outgoing rows to be at least one. Bound the maximum side mass by a dual price. Write nonnegative weights x in sixtieths. Every constraint is a row of Hx≤b, with signed entries in {−1,0,1}; negative outgoing rows encode the lower bounds. The coordinate caps are unit rows with b=30,45 or 60. For every nonnegative integer y with Hᵀy≥6000·1, weak duality gives 6000 Σx_i≤bᵀy. A floating simplex chooses tentative dual prices. All prices are rounded to integers; any shortfall on a column is repaired by adding exactly that shortfall to its cap-row price. Then y≥0 and every inequality Hᵀy≥6000 is verified in integer arithmetic before using bᵀy. Failure to propose a good numerical price weakens the filter. Intersect both side caps with (A−1)(B−1)>1/2 and the admissible choice of the side with mass greater than 27/10. The score comparisons respect the scale 360000 per unit of mass. The cap of a side is the largest verified bound over all designated exceptions, so every allowed weighting is covered.

| Mark split | Previously retained | Newly excluded | Still retained | Potential large-side choices |
| --- | ---: | ---: | ---: | ---: |
| 4+4 | 41,788 | 7,693 | 34,095 | 36,782 |
| 4+5 | 16,098 | 308 | 15,790 | 16,292 |

Run `node verify_five_six_heavy_prices.mjs 4` and `node verify_five_six_heavy_prices.mjs 5` for the individual core rows. These 49,885 surviving extensions are an open frontier.