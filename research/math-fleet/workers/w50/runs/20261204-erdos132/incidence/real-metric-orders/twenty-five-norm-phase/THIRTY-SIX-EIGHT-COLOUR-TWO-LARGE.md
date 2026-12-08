# Eight inner colours in the 36-extra large-digit matching cases

The proof from THIRTY-FIVE-TWO-LARGE-ROOTS.md extends to the following twenty-three cases; run `node thirty-six-eight-colour-two-large.mjs`. Every row has zero remaining child partitions after the marked-segment and fixed binary palette tests. The n=39 singleton family (1,19,19) already follows from SINGLETON-THREE-DIGITS-ALL.md, including its possible nine-colour branch. This table claims the eight-inner-colour alternative only.

An ordinary 14-point core on at most seven physical distances would force the usual seven-distance triangular lattice or regular-fifteen palette, using the published seven-distance classification and stable torsion. The larger digit has 17–19 sites. It contains at least two sites with no D neighbour: diameter endpoints are in convex position, and an eight-distance convex 16-set or 17-set would be regular 16, a punctured regular 17, or regular 17 by Altman–Fishburn, all excluded by stable prime-to-five torsion. Thus at most 15 sites can be diameter endpoints. On the ordinary lattice palette plus one unknown larger D the two-pin extension forces the full eight-hexagon palette. On the regular-fifteen palette no such large digit is possible. The fully fixed eight-hexagon alternative contributes at most nine square-twelve edges in each large digit. Even a five-site extra group supplies at most ten more, hence ≤28, below the least global demand 40. The same counting excludes an internally all-distinct large digit with its eight-colour classified palette.

Consequently the external-edge bipartite diameter graph in each large root supplies matchings of size at least A−13 and B−13. The existing joint common-scale grade applies. The small part at this scale can now consist of several independent root digits: enumerate every integer partition for each small digit separately, concatenate their child multisets, and count inner pairs only inside the original groups. In particular two independent two-site digits are never replaced by one four-site digit. The numeric receipt has the following scalar/physical counters:

|B|A|Other nonsingleton group(s), or one singleton represented as 1|n|Scalar|After fixed-palette aggregate|Final|
|---:|---:|---|---:|---:|---:|---:|
|19|18|2|39|134|16|0|
|19|17|3|39|136|15|0|
|18|18|3|39|176|29|0|
|19|16|4|39|247|73|0|
|18|17|4|39|229|64|0|
|19|15|5|39|0|0|0|
|18|16|5|39|0|0|0|
|17|17|5|39|0|0|0|
|19|17|2,2|42|0|0|0|
|18|18|2,2|42|0|0|0|
|19|18|2|42|18|0|0|
|19|18|2|43|7|0|0|
|19|18|2|44|0|0|0|
|19|18|2|45|0|0|0|
|19|17|3|42|0|0|0|
|19|17|3|43|0|0|0|
|18|18|3|42|0|0|0|
|19|19|1|42|17|4|0|
|19|19|1|43|10|3|0|
|19|19|1|44|5|1|0|
|19|19|1|45|1|0|0|
|19|19|1|46|0|0|0|
|19|19|1|47|0|0|0|

For one deep hue the recorded marks exceed the seven-cross-colour support bounds. For two deep hues, the two-point and three-point child options, the pentagonal ratio, and the short-edge rhombus ratio are all included in binaryRow; the remaining deep mass cannot meet both palette quotas. A seven-deep, one-cross-colour row would put a 17-site or larger parent in two adjacent homogeneous distance classes, excluded by the equal-radius center argument in THIRTY-THREE-JOINT-MATCHINGS.md. All remaining intermediate roots with maximum size below twenty and ≥6 supports have precisely one of the patterns listed here.