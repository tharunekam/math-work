# The first three global prices at rank twelve

For an increasing twelve-term integer B₃ row a₁,…,a₁₂, define its price as maxᵢ aᵢ/i³. The complete price spectrum at or below 51/100 consists of three rows.

| Price | Unique row | Critical rank |
| --- | --- | --- |
| 667/1331 | 0, 4, 7, 27, 32, 93, 137, 212, 355, 500, 667, 864 | 11 |
| 41/81 | 0, 2, 5, 21, 41, 95, 159, 245, 369, 432, 671, 868 | 9 |
| 509/1000 | 0, 3, 8, 27, 63, 64, 172, 242, 319, 509, 658, 879 | 10 |

In particular the optimizer is isolated from the next price by 41/81−667/1331=544/107811. The next increase is 509/1000−41/81=229/81000. All three critical ranks are unique within their respective rows.

Two independent exact-integer JavaScript searches reproduced the full depth histogram 1, 4, 32, 442, 6864, 89232, 652247, 1903423, 1346613, 150942, 1993, 3. These add to 4,151,796 visited rows. The first term must be zero since its deadline is below one. The first search carries twelve signed coefficient bitsets and enumerates candidate bits from low to high. The second carries just the ordinary one-, two-, and three-sum sets. At each fresh prefix it reconstructs both collision masks by shifting the ordinary three-sum set by all old row entries. This second search visits candidates from high to low. Both terminated with exactly the three displayed rows. Direct sorting and counting of unordered triples with repetition found 364 distinct triple sums in each row. FrontierInsertionIff.insert_iff is the previously verified justification for the two exclusions at a strictly increasing extension.

The certificate data and replay script are rank12-low-price-spectrum.json and verify_rank12_low_price_spectrum.mjs. DescendingRowAudit.lean and RankTwelveSpectrumRows.lean stage independent Lean positive-witness checks for the three B₃ conditions, all thirty-six rank inequalities, the strict orders, and the three exact critical prices. Their kernel receipts and a kernel proof of the full exhaustive lower statement are pending. The two completed native traversals carry no assumption about unresolved larger ranks.

## Least thirteenth entries for the three rows

The exact first extensions of the first, second, and third rows are respectively 1573, 1589, and 1484. All 708, 720, and 604 integer candidates strictly between the last old term and the first extension fail via the one-copy rule. In each case the extended row has all 455 unordered triple sums distinct. Thus every continuation that stays below the rank-twelve price 51/100 has thirteenth-entry ratio at least 1484/2197. The corresponding ratios for the individual rows are 121/169, 1589/2197, and 1484/2197. The fact that the least thirteenth entry occurs for the third-best rank-twelve row records a genuine tradeoff between the two finite horizons.

RankTwelveSpectrumExtensions.lean formulates both attainment and universal lower bounds for any ambient B₃ set containing the indicated row. The exact no-intermediate-value tests are single-mask zero checks. Their complementary native replay verify_rank12_first_extensions.mjs checks every intermediate integer separately and independently recounts all triple sums at each claimed first extension. The kernel classification of all rank-twelve rows remains a separate job.
