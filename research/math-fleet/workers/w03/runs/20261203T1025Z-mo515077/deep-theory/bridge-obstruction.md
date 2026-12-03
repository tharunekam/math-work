# A rank threshold cannot locate the peak

For even $n>2$, fix $d\ge1$ and use the notation of [the terminal theorem](terminal.md). Let $N=|U_d|$, $c$ be the number of connected components of $U_d$, $F$ the number of native hexagons it contains, and $e$ the number of edges from $L_{d-1}$ to $L_d$. Summing degrees in the cubic graph gives $|E(U_d)|=(3N-e)/2$. Consequently
$$
 \sum_{C\subset U_d}\tau(C)-c=(N-e)/2-F,
$$
where the sum is over connected components. A vertex lies on at most two native hexagons. A vertex of $L_d$ lies on at most one hexagon fully in $U_d$, since the two native hexagons through that vertex together contain all three of its incident edges and one edge leads to a predecessor. Counting incidences yields $6F\le2N-h_d$ and hence
$$
 \sum_C\tau(C)-c\ge \frac{N-3e+h_d}{6}.
$$

The edge count on this right side follows directly from the quotient sphere histogram by $e_{-1}=0$ and $e_j=3h_j-e_{j-1}$, where $e=e_{d-1}$. The following numbers use the independently cross-checked archived histograms, with no new enumeration.

| Level $n$ | $d$ | $h_d$ | $h_{d+1}$ | $N$ | $e$ | Lower bound on $\sum_C\tau(C)-c$, rounded up |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 11 | 376 | 370 | 1,206 | 510 | 9 |
| 40 | 17 | 2,523 | 2,406 | 13,802 | 3,810 | 816 |
| 40 | 18 | 2,406 | 2,193 | 11,279 | 3,759 | 402 |
| 40 | 19 | 2,193 | 1,959 | 8,873 | 3,459 | 115 |

In these rooted congruence graphs some component necessarily has rank at least two while the quotient spheres have already begun decreasing. Thus the implication “if the all-components-at-most-one condition fails, the next sphere is at least as large” is false. The terminal theorem is sufficient for continued descent. It cannot identify the peak through that converse. [Archived quotient histograms](../quotient/crosscheck.jsonl)

The subsequent component diagnostic sharpens the obstruction. At $(n,d)=(40,17)$ the tail has 202 components and maximum residual rank 1,716. Exactly one component has a positive local sphere difference even though the global difference is $2{,}406-2{,}523=-117$. At $(193,28)$ one component likewise increases locally while the global quotient sphere drops from 580,311 to 556,420. Thus imposing nonincrease separately on all components beginning at the global peak also fails for these actual rooted spheres. At even level 40 all component ranks first reach zero at radius 24, seven steps after the peak. [Component diagnostic](../tail-diagnostic/results/summary.json) · [Independent distance-label and component checks](../independent-review/tail-diagnostic.md)

For the even quotient, the exact component degree sum leaves a specific quantitative question. After a first strict decline, the sum over tail components of
$$
 b_2+|U_{d+2}\cap C|+2-b_0-2\beta(C)
$$
must stay nonnegative. For the original group this comparison must be adjusted at the radii in [the lift formula](layers.md). Counting only the residual rank or the size of the tail cannot establish this inequality in the interval identified above. A further attack needs a bound on the competing incidences in this interval, or an actual modulus at which the adjusted inequality reverses. For odd levels the horizontal covered $s$-pairs can contribute to a reversal; the isolated pair of horizontal faces is ruled out separately in [the inversion test](odd-pair.md).
