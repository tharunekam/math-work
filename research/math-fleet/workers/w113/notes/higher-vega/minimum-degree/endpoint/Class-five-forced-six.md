# Every realization of boundary class 5 contains a tight six-cycle

Let the twelve positive landmark vertices have the class-5 rows in the [critical landmark census](critical-landmark-census.json), using its zero-based numbering. Assume that the positive support is maximal triangle-free, every vertex has weighted degree at least one third, and all vertex types at these twelve landmarks have size four. A vertex's type consists of the landmark indices adjacent to it. Connected vertices have disjoint types, since a shared landmark would make a triangle.

Landmarks 5 and 10 are nonadjacent. Maximality gives them a common neighbor $x$. Among the twenty admissible types, the unique type containing both 5 and 10 is $1313=\{0,5,8,10\}$. Likewise the nonedge $(6,9)$ has a common neighbor $y$ of the unique type $833=\{0,6,8,9\}$. Neither type occurs as a landmark row, and their intersection contains 0 and 8. The vertices $x,y$ are distinct and nonadjacent. The four original landmark rows and these two explicit neighborhoods give the induced cycle
$$
 x,5,9,y,6,10,x.
$$

Put $S=\{5,6,9,10\}$. For a vertex of any allowed type $C$, the number of neighbors on this cycle is at most
$$
 |C\cap S|+\mathbf1_{C\cap1313=\varnothing}+\mathbf1_{C\cap833=\varnothing}.
$$
This integer equals two on each of the twenty types. The sum of the six weighted degrees is at least $6/3=2$. Double counting gives an upper bound of two, since total vertex mass is one. Equality follows. Every cycle vertex has weighted degree one third, and every positive-weight vertex has exactly two neighbors on the cycle. In the ordinary graph setting the same argument counts vertices with mass $1/n$. Thus this entire twelve-slot class reduces to the tight six-cycle problem.

A separate witness follows from the nonedges $(0,11)$ and $(1,8)$. Their forced common-neighbor types are $3585=\{0,9,10,11\}$ and $1794=\{1,8,9,10\}$. The cycle is $x,0,1,y,8,11,x$. The same twenty-type upper count again equals two. In either proof every upper bound is attained at every positive vertex. Any representative of a forced type may serve as its cycle vertex. Hence each of types 833, 1313, 1794 and 3585 has complete adjacency to every disjoint positive type. Triangle-freeness then forbids edges between the other two classes in each partition triangle containing one of these four types.

The rational-free checker regenerates all 26 independent four-sets, performs the original maximality filtering to obtain twenty, verifies both unique common-neighbor choices and all fifteen induced adjacencies per cycle, and records all forty neighborhood bounds. Run `python3 -S verify_class5_forced_six.py`. [Complete computed bounds](class5-forced-six.json)
