# Thirty-six extras, five roots and heavy digits on six or more supports

In a stable F25 chart, the five-root census at t=36 leaves (1,2,6,7,25). The 25-site digit needs at least nine true inner distances by the unrestricted eight-distance size bound g(8)=19. At n=41 each ordinary colour requires 42 pairs. The inner-pair budget is 337, so at most one D edge is possible after paying for eight ordinary colours. Removing one endpoint of every D edge from the 25-site digit leaves at least 24 sites on ≤8 hues, impossible. The same calculation excludes the one remaining six-root shape after the product census. It is (1,1,1,5,9,25), with inner budget 346 and ordinary demand 43. It permits at most two D edges and hence leaves ≥23 sites. In both cases ten inner hues already exceed the edge budget.

At supports 6,7,8, `outside-pin-product.mjs` on the output of `outside-pin-bank-caps.mjs` visits the following weighted placements.

|Support|Profiles|Placements|Residual placements|
|---:|---:|---:|---:|
|6|139|4361214|10|
|7|138|28873306|0|
|8|4|749504|0|

At supports 9–13 the heavy threshold m≥20 gives 167 profiles, distributed as 38,3,34,47,45. Run `node thirty-six-heavy-weighted-shells.mjs coarse.txt`, where coarse.txt is the stdout of `outside-pin-bank-caps.mjs`. The first necessary test uses all positive portfolios with total C=floor(cross pairs/(n+1)), the two-pin shell cliques, and the outside weight capacities proved in THIRTY-FIVE-HEAVY-SHELLS.md. Only four profiles remain. For those, enumerate every candidate total from four to C and each distinct placement of the outside weights on the candidate shell. For a specified true portfolio Q, each bank h must have actual weighted mass ≥Q[h](n+1). The results are:

|s|Nonsingleton weights|C|Weight assignments after pin capacities|Assignments paying every bank|
|---:|---|---:|---:|---:|
|9|13,25|13|15960|0|
|10|13,25|13|5280|0|
|12|2,2,2,2,2,5,28|15|48|0|
|12|2,2,2,4,4,28|15|96|0|

The initial test at total C permits padded portfolios: enlarging a true portfolio weakens the pair-product constraints and can only relax singleton-bank degree restrictions. The mass-paying second test enumerates actual totals without padding. This covers all 36-extra heavy roots on six or more occupied digits.