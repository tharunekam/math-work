# Joining two catalogued seven-dimensional maximizers

Fix the coordinate order in the 544 labelled masks of *q7_extended_classes.txt*. Choose two masks, allowing equality, and translate either one by any of the 128 seven-bit vectors. Over every such placement, the largest square-free eight-cube formed by adding arbitrary edges between the two seven-cubes has **680 edges**. The family includes every translation and uses the listed relative coordinate orientations. An independent permutation of the coordinates of one facet can give other placements.

For a lower graph \(A\) and translated upper graph \(B\), an additional edge is specified by a site in \(Q_7\). Two occupied sites form a full square exactly when their joining base edge belongs to \(A\cap B\). Both facets are already square-free. Thus the largest allowed site set is a maximum independent set of the bipartite graph \(A\cap B\). By König's theorem it has size \(128-\nu(A\cap B)\), where \(\nu\) is the maximum matching size. Since both facets have 304 edges, the optimum for these facets is \(736-\nu(A\cap B)\).

The C++ scan checks all 544 input masks against every square before matching. Bits within a direction follow increasing endpoints with that bit zero, and directions occupy consecutive 64-bit blocks starting at the least significant end. Each bipartite side of the seven-cube can be indexed by its six low bits since the seventh bit is determined by parity. The scan greedily constructs a matching, then seeks augmenting paths from unmatched vertices. During maximization it can stop as soon as a matching proves the current join cannot exceed the incumbent. Consequently the histogram in the receipt counts returned lower bounds on matching size. The final minimum matching size is exact. Swapping facets and translating both by the original offset takes the ordered placement \((A,B+t)\) to \((B,A+t)\). The number of tested placements is therefore \(128\cdot544\cdot545/2=18{,}974{,}720\).

The extremal placement uses the mask at zero-based index 10 in both facets and translates the upper facet by 127. The matching has 56 edges and a complementary minimum vertex cover leaves 72 independent sites. Their parity-side masks in the six-low-bit indexing are `dda5a566a566665f` and `fa6666a566a5a5bb`. The Python replay builds the actual 680-edge graph. Its 1,792 squares have occupancy histogram \((0,198,220,1374,0)\). The replay also computes all 768 exact matching sizes for the three-index sample \((0,272,543)\) using a separate endpoint-pair implementation and reproduces its maximum of 678. In one additional test, exchanging coordinates 0 and 1 of mask 543 and pairing it with the unchanged mask 0 gives a maximum of 672 over their 128 relative translations.

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror q8_facet_pairs.cpp -o q8_facet_pairs
./q8_facet_pairs q7_extended_classes.txt 0 544 0
python q8_facet_pairs_check.py q7_extended_classes.txt q8_facet_pairs.txt ./q8_facet_pairs
~~~

The last argument of the C++ program is zero for an exact maximum. A target from 672 through 736 checks for placements reaching that edge count. The first two integer arguments select a half-open range of first indices while the second index always runs from the first to the end of the input.
