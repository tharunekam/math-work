# Exact finite prices through rank nineteen from the three lowest-price twelve-term rows

The first three global rank-twelve rows, in increasing order of their exact price, are recorded in RankTwelveLowPriceSpectrum.md. Prescribe each of those rows as the first twelve entries and minimize the maximum of aᵢ/i³ through the indicated rank.

| Rank | First seed | Second seed | Third seed |
| --- | --- | --- | --- |
| 13 | 121/169 | 1589/2197 | 1484/2197 |
| 14 | 1003/1372 | 1617/2197 | 1615/2197 |
| 15 | 509/675 | 2668/3375 | 887/1125 |
| 16 | 811/1024 | 1683/2048 | 1765/2048 |
| 17 | 1877/2197 | 4302/4913 | 4498/4913 |
| 18 | 4674/4913 | 692/729 | 2803/2916 |
| 19 | 2003/2048 | 3358/3375 | 4109/4096 |

Every one of these 21 prescribed finite optima has exactly one minimizing row. The minimizing row can change when the horizon increases. The complete rows and their critical ranks are in rooted-twelve-through-nineteen.json.

The best of these rank-nineteen witnesses is

$$
(0,4,7,27,32,93,137,212,355,500,667,864,2006,2615,3195,4006,4425,5358,6275).
$$

It gives the unrestricted upper bound 2003/2048 at rank 19. Its maximum occurs at rank 16, where 4006/4096=2003/2048. Two of the prescribed seeds have rank-nineteen continuations with coefficient at most one. At the third seed the coefficient must exceed one. These comparisons are between the explicit finite minimax prices.

For seeds one and two the search enumerated every increasing B₃ prefix under a coefficient-one deadline. For seed three it used 11/10. The respective numbers of visited nodes were 20,385, 31,325, and 360,939; the numbers of terminal rows were 3, 1, and 3,972. Each run examined every intermediate depth. Every reported minimizing price fits under that run's uniform cap. Any row with a lower price at its given depth would itself fall inside the enumerated finite tree.

Two independent exact bitset implementations agreed on every depth histogram, every optimum ratio, every multiplicity, and the full row of every unique minimizer. One uses ordinary sumsets and recomputes both collision masks at every node. The other updates twelve signed coefficient masks and examines the candidate bits in reverse order. Both accept strictly increasing extensions according to FrontierInsertionIff.insert_iff. The replay program is verify_rooted_twelve_through_nineteen.mjs. The standalone positive-witness modules RootedTwelveUpperFirst, RootedTwelveUpperSecond, and RootedTwelveUpperThird state all 21 upper witnesses using GlobalCubicCertificate.Attains. The first also states the unrestricted FrontierMinimax.numerator bound at denominator 2048. Their pinned kernel replay is pending. The uniqueness and rooted lower bounds in this table currently use the two completed native enumerations.
