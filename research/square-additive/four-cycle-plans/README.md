# Four-cycle schedules for the 71 square-additive grids

The [certified plans](verified-campaign.json) give a separate schedule for each original table and each effective prime-block limit 5, 6 and 7. One four-column ordering can serve two of a table's six five-column subsets. The schedules share these orderings and charge each once. The cost unit is one primitive unsigned divisor ratio. The work recorded here selects and verifies schedules.

| Effective blocks | Selected orderings across 71 tables | Ratios in the schedules | Certified lower bound | Tables with proved minimum |
| --- | ---: | ---: | ---: | ---: |
| At most 5 | 793 | 721,272,595,720 | 720,895,155,528 | 61/71 |
| At most 6 | 1,441 | 4,283,324,907,232 | 4,239,282,459,992 | 39/71 |
| At most 7 | 2,214 | 11,002,845,411,496 | 10,871,588,857,560 | 47/71 |

All 45 orderings on all 71 tables cost 23,377,565,316,152 ratios. The three budgets are independent thresholds. Each threshold covers every one of the 426 five-column subsets, together with the previously checked signed-root and paired-product cases. Every selection of these fixed orderings at the stated threshold costs at least the corresponding certified lower bound.

## Cheapest campaigns and integer sizes

| Table | At most 5 | At most 6 | At most 7 |
| --- | ---: | ---: | ---: |
| 2 | 18,761,344 | 60,885,088 | 131,257,696 |
| 6 | 54,022,656 | 128,825,424 | 270,017,760 |
| 11 | 82,892,448 | 194,321,952 | 389,567,328 |

For the original 61-bit implementation, table 2 fits the engine condition $\max(|L|,|H|)<2^{61}$ in full at all three thresholds. With this limit, table 6 also admits complete five-block schedules for its two five-label subsets omitting column 4 or column 5 (zero-based). No other five-label subset has complete coverage at these thresholds using the existing 61-bit orderings. Plans that require larger products carry the exact bit length per ordering. Each threshold's `tables_ascending_cost` field ranks all 71 tables. Within each table, `indices` gives the selected orderings sorted by individual cost. The threshold schedules can share previously executed orderings, although they need not be nested.

Table 2 already has a [full four-cycle search receipt](../four-cycle/table2.json). For the two further engine-accessible five-column subsets on table 6, the three orderings of columns 0–3 jointly cost **12,300,288** unsigned ratios. The orderings $(0,1,2,3)$, $(0,1,3,2)$ and $(0,2,3,1)$ cost 3,991,680, 2,395,008 and 5,913,600 respectively. The independent checker enumerates all 16 subsets of the four 61-bit-safe orderings to certify this minimum. The wide-integer engine can execute orderings with larger fixed products.

## Coverage test

At each effective prime block, reverse the common root sign to make the first of five roots positive and encode the other four signs by a vector in $\mathbf F_2^4$. Reversing any root globally translates these vectors. Thus each nonempty support has a translate containing zero. Repeated vectors yield the same quadrant data. A support of cardinality $s$ containing zero is determined by choosing its other $s-1$ vectors from 15.

The earlier searches cover all supports of affine dimension below four. Such a support has a nonzero orthogonal vector in the four relative coordinates. Appending the first root when the vector's weight is odd gives a nonempty even subset of two or four roots. Its sign product is constant over the prime blocks, so two root signs agree projectively or two disjoint pairs have the same product signs. The earlier signed-root and paired-product algorithms cover these alternatives, including integer denominators. The independent checker detects these cases directly by comparing the five column sign words and their ten pair differences.

For a remaining full-rank support and an ordering $(a,b,c,d)$, compute the two parities on edges $ad$ and $bc$ at every block. The ordering is eligible exactly when at least one of the four quadrants is absent, the condition supplied by the signed four-cycle argument. The planner selects at least one eligible ordering for each support. There are 840 full-rank supports of size 5, 2,688 of size 6 and 4,900 of size 7 containing zero. A selected schedule is checked against every support of each smaller size as well. The checker recomputes the quadrant patterns directly, counts all previously covered dependent supports and verifies the six schedules induced by each table's shared orderings.

## Certificate of cost

For an ordering, $L=(c_a-c_b)(c_c-c_d)$ and $H=(c_a-c_c)(c_d-c_b)$. Its ratio cost equals $\prod_p(1+v_p(|L|)+v_p(|H|))$, obtained by assigning each prime's positive exponent to either side of the reduced ratio or to neither side. All 3,195 costs were also matched against the independently supplied cost routine.

On one five-label set, exhaustively testing all $2^{15}$ selections yields 140, 936 and 207 inclusion-minimal valid schedules for the three thresholds. The rational certificate splits every ordering's integer cost between its two incident five-label sets. The denominator is 4,096; the first share is assigned to the smaller omitted-column index. For each five-label set, the minimum assigned price among all its valid schedules is a lower bound on the total price it pays. Summing the six minima and rounding up to a multiple of the gcd of all costs yields the per-table bound. This proof uses exact integers and does not depend on the optimizer's numerical status.

The plan's SHA-256 is `5201cdf947ade0421ebeb957e8a1894baa52f9478fe3695f79cd30c13b3d1ccb`. To verify the selected orderings, all quadrant conditions, numeric costs, cost-share certificates, and native limitations, run

```sh
python3 verify_campaign.py --plan verified-campaign.json --seeds ../../rational-fifth-row/seeds.json
```

To construct candidate schedules from the same inputs, run the commands below. The first uses weighted set cover followed by pair replacements. The second uses local convex combinations and binary ordering decisions to improve the schedules. Its optimization stage uses NumPy and SciPy. Numerical solver versions and time limits can produce different schedules. The standard-library verifier tests independently whether any supplied plan and its rational certificates are valid.

```sh
python3 plan_campaign.py --seeds ../../rational-fifth-row/seeds.json --output candidate.json
OPENBLAS_NUM_THREADS=1 python3 tighten_campaign.py --input candidate.json --output new-plan.json
python3 verify_campaign.py --plan new-plan.json --seeds ../../rational-fifth-row/seeds.json
```
