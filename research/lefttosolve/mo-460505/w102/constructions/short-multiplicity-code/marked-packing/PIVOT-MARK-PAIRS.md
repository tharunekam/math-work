# The nonpivot marked packing at a short of weight twelve

Let z be a short of weight 12. The 72 projected nonpivot planes each contain four marked points. A marked point y lies in exactly 3w(y) such planes. Since two projected planes that share a line have precisely one mark on that line, a pair of marks occurs in at most one plane. All 288 mark incidences are therefore a linear four-uniform packing on the positive marks, with total point weight 96. The argument gives

\[
\sum_{y\ne z} w(y)^2\le 288.
\]

Write m for the largest nonpivot weight and n for the number of positive nonpivot marks. The 3m planes at a point of weight m meet its 9m other marks without repetition. Thus n≥9m+1. Also 1≤w≤m on the support, so w²≤(m+1)w−m. Summation gives the elementary first bound S≤96+m(95−9m)≤346.

For any r heaviest positive marks let B be their total weight. Across the 72 planes their incidence counts c_P total 3B. They contribute at most r(r−1)/2 distinct pairs. If 3B=72q+b with 0≤b<72, convexity gives

\[
\binom r2\ge\sum_P\binom{c_P}{2}\ge72\binom q2+bq.
\]

The second bound is attained among arbitrary occupancy vectors by distributing counts as evenly as possible. It is equivalent to the three linear inequalities obtained using slopes a=1,2,3 and the trivial lower bound zero.

Scanning the 2,533,326 nonnegative integer solutions to ∑_{i=1}^9 i n_i=96 gives the following after the support and prefix tests. The recursive Python calculation and an independent exhaustive C++ partition generator agree on all maxima.

| Largest weight | Qualifying histograms | Maximum S |
|---|---:|---:|
| 1 | 1 | 96 |
| 2 | 48 | 192 |
| 3 | 768 | 288 |
| 4 | 4237 | 290 |
| 5 | 6739 | 272 |
| 6 | 5311 | 260 |
| 7 | 2645 | 256 |
| 8 | 705 | 266 |
| 9 | 30 | 210 |

Only one histogram exceeds 288. Its positive support consists of six points of weight 4, twenty points of weight 3, one point of weight 2 and ten points of weight 1. Each maximum mark pairs with every one of the 36 other marks. Each minimum mark thus meets six maximum marks in three planes. It counts at least three pairs of maxima over those planes. All ten minima together count at least 30 incidences with maximum pairs. The fifteen maximum pairs each occur in a single plane and have room for at most two minima. Equality follows. Every minimum therefore lies on three planes containing exactly two maxima, and every maximum-pair plane contains exactly two minima. These fifteen planes use every occurrence of a minimum. Each maximum belongs to twelve planes, five of them already used. The other seven contain one maximum and three middle points. There are 42 such planes, leaving fifteen planes containing only middle points. The 21 middle points must then supply at least 42·3+15·6=216 different pairs, exceeding their 210 pairs. This contradiction rules out 290.

The bound is exact for the linear four-uniform packing and tangent matching conditions used here. In Z/32 take the translates of the blocks {0,2,5,9} and {0,1,12,18} and the eight cosets of {0,8,16,24}. Each point has degree 9. The nonzero internal difference sets of the two full blocks consist of twelve distinct residues each and are disjoint from each other and from {8,16,24}. Thus each pair occurs at most once and there are 72 blocks. Weight three on these 32 points, with the remaining 79 marked points at zero, gives total 96 and square sum 288. The tangent-type relaxation accepts k=0,j=7 on all 72 planes, with no isolated tangent components. Realization as planes in the ambient projective geometry is a stronger condition and remains open for this construction.
