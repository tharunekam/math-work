# Cross-center line flags and signed direction moments

The two-point table in [signed-direction-moments.md](signed-direction-moments.md) has a disjoint row with second binomial moment 156. This meets its stated fixed-center equations. Summing over centers exposes a further condition which that table violates. The replacement below meets both the signed two-point inequalities and the aggregate line and reflected-triple constraints. Its largest projected intersection away from the diagonal is five.

## Counting the disjoint row twice

For two disjoint physical planes \(P,R\), put \(s_z=|t_z(P)\cap R|\). Nonzero contributions come from the 107 points outside both planes. The [line profiles](joint-profiles.md) give, with \(E\) the total number of coplanar line pairs and \(B,C\) the counts of pairs of types B and C,
\[
 J=\sum_z {s_z\choose2}=2E+B+C,\qquad
 N=\sum_z {s_z\choose3}-C.
\]
Here \(N\) counts reflected noncollinear triples on this ordered plane pair. Each exterior line with degree \(m\) is in \(2m\) planes disjoint from \(P\). For fixed \(P\) the 2,120 exterior lines have total degree 3,120. Since \(m^2\ge3m-2\) for every integer \(m\), the mean of \(E\) over the 240 disjoint partners is at least \(2(3\cdot3120-2\cdot2120)/240=128/3\). There are 120 choices of \(z\) missing \(P\). Thus the old disjoint-row moment 156 would give mean \(J=156/2=78\), whereas the independent count forces \(J\ge256/3\) on average.

Let \(g=n/1463\), where \(n\) counts noncyclic local planes. Consider this feasible assignment of **averaged** exterior-line types per plane. Here \(b,c\) count local B and C pairs among the \(m\) occupied places.

| \(m\) | \(b\) | \(c\) | Number of exterior lines |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 1120 |
| 2 | 1 | 0 | \(128+480g\) |
| 2 | 0 | 1 | \(240g\) |
| 2 | 0 | 0 | \(872-720g\) |

The four sums of \(1,m,b,c\) are \(2120,3120,1248+480g,240g\), as required. Each line is counted \(2m\) times when the disjoint partner varies. It follows that the mean values per disjoint ordered pair are
\[
 E=128/3,\quad B=172/15+8g,\quad C=4g,\quad J=484/5+12g.
\]
At an individual root the corresponding exterior direction degree profile is permitted by the [secant constraints](exterior-secants.md) with 28 degrees one and 25 degrees two among the other 53 directions. Summation over the 120 centers introduces a factor three because an exterior line has three points. The assignment here specifies the averaged window counts; it does not assert that every plane or every marked point realizes those counts.

## A positive table at every rooted-profile corner

At a root \(z\), average over its 143 planes. For a single rooted local model let \(d,i\) count doubled direction triples and those in which the two local lines touch. The four possible triples \((d,i,u)\) are \((6,6,0),(4,4,1),(4,3,1),(6,4,1)\), where \(u\) is one precisely for the noncyclic model. Normalize \(q=13d/5\), \(r=13i/5\). Convex mixing gives the fixed-root averages of the two doubled-line parameters, since each local doubled triple contributes 24 incidences on 1,320 exterior planes. The mixture of \(u\) gives the fraction of noncyclic root planes. Upon averaging roots this fraction is exactly \(g\).

Write \(h\) for the number of shared physical endpoints and \(s\) for the number of common directions of an ordered pair of distinct exterior planes. Choose the disjoint row, indexed by \(s=0,\ldots,5\), to be
\[
 (98/5+16u,\ 504/5-24u,\ 218/5,\ 50+8u,\ 0,\ 0).
\]
It has mass 214, first moment 338 and second binomial moment \(2(484/5+12u)\). Its third binomial moment is \(50+8u\). After averaging centers and dividing by two, the combined identities give mean \(N=(25+4g)-4g=25\).

Put \(x=484/5+12u-78+6r\). In row \(h=3\) the only occupied sizes \(s=3,4,5\) have weights \(26+x,260-2x,x\). Row \(h=1\) has mass 819, first moment 1911, second binomial moment \(2028-x-2(484/5+12u)\) and third binomial moment \(1040+12q-(50+8u)-3x\). Set its size-five weight to \(30+16u\). These five conditions determine its other four weights at sizes one through four. All corner weights and the exact harmonic-energy digests appear in [cross-center-flag-moments.json](cross-center-flag-moments.json).

Across all roots, local enumeration gives mean \(q=78/5-4g\) and \(r=78/5-6g\). The last two rows simplify to the following global averages.

| \(h\) | \(s=1\) | \(s=2\) | \(s=3\) | \(s=4\) | \(s=5\) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 177 | \(342-16g\) | \(180+48g\) | \(90-48g\) | \(30+16g\) |
| 3 | 0 | 0 | \(692/5-24g\) | \(176/5+48g\) | \(562/5-24g\) |

The [integer checker](cross-center-flag-moments.cjs) evaluates table entries in fifths, checks all physical and mixed marginals, and passes the diagonal to the same exact 105-level Johnson inversion used for the fixed-root signed witness. Every level is positive except \((0,1),(0,2),(1,0),(1,1),(2,0)\), which are exactly zero. Each level is affine in the table, giving its sign at every convex mixture. Run `node cross-center-flag-moments.cjs` to regenerate the receipt.

These calculations establish fractional feasibility of the displayed fixed-root and cross-center marginals together. Incidence realization would require compatible actual planes at all centers and integer line-profile assignments for individual plane pairs.

## An integral obstruction from three coplanar pairs of lines

Write \(W_j\) for the number of ordered choices of a physical plane \(P\) and a disjoint physical line \(M\) with \(m(P,M)=j\), summed over all 1,463 planes. The quantity
\[
 \sum_{P,M}{m(P,M)\choose2}
\]
counts every unordered triple of mutually disjoint, pairwise coplanar lines with no common plane exactly three times. Indeed two lines \(L,K\) of \(P\) paired to \(M\) belong to distinct planes through \(M\); their sections on \(P\) are disjoint. Conversely the third line of a noncoplanar triangle misses the plane of the other two. If it met that plane, its intersection point would lie on either of the other lines by intersecting their coplanarity planes, contrary to the hypothesis. Each of the three choices of distinguished line is therefore counted.

The elementary identity \({m\choose2}=(m-1)+1_{m=0}+1_{m=3}+3\cdot1_{m=4}\) gives
\[
 \sum_{P,M}{m\choose2}=1{,}463{,}000+W_0+W_3+3W_4.
\]
Consequently \(W_0+W_3\equiv1\pmod3\). In particular an actual geometry must have an exterior line of degree zero or three. This excludes exact integral attainment of the averaged \(m=1,2\) assignment.

One can also keep a label on each coplanar line pair. For any collection of the three local types, let \(a(P,M)\) count the labelled pairs incident to \(M\) among its \(m\) pairs on \(P\). Summing \((m-1)a\) over the windows counts each labelled edge of each noncoplanar triangle twice, once at each endpoint. Thus this sum is even, and equals twice the number of these triangles with a distinguished edge of one of the selected types.

Take \(a=b+c\). The total collision count over ordered disjoint plane pairs is \(\sum_{P,M}(4m^2+2ma)\). For \(0\le a\le m\le4\),
\[
 4m^2+2ma-(-12+14m+4a)=(m-2)(4m-6+2a)\ge0 .
\]
The residual is at least twelve at \(m=0\), and at least six at \(m=3\). Since \(\sum a=1248\cdot1463+720n\) is even and \(\sum(m-1)a\) is even, the entire residual sum is divisible by four. The congruence above therefore forces at least eight units beyond the fractional bound:
\[
 \sum_{P,R\ {\rm disjoint}}\sum_z {s_z\choose2}
 \ \ge\ 23{,}232\cdot1{,}463+2{,}880n+8 .
\]
The sums here treat \(P,R\) as ordered. This integrality argument forces degree-zero or degree-three windows; it supplies no per-plane lower bound of four degree-three exterior directions, which would be necessary for a proper nine-overlap.

## Perturbing the fractional boundary

For comparison one can meet the global three-line divisibilities while still keeping all projected intersections at most five. Use two degree-zero windows per plane on average, 1,116 degree-one windows all of type B, and 1,002 degree-two windows. Of the latter assign \(66+240g\) two B pairs, \(120g\) two C pairs, and \(936-360g\) two A pairs. The triangle counts admit a global integral assignment at this level: \(312\cdot1463-120n\) triangles of type AAA, \(22\cdot1463+80n\) of type BBB, and \(40n\) of type CCC. A vertex of a monochromatic triangle contributes one corresponding two-pair window.

The mean \(E,B,C,J\) become \(427/10,23/2+8g,4g,969/10+12g\). Adjust the earlier disjoint row by \((2,-4,2,0,0,0)/10\), the singleton row by \((0,-3,6,-3,0,0)/10\), and the line-intersection row by \((0,0,0,1,-2,1)/10\), including size zero in each list. All four sets of 105 signed harmonic levels again have the same five zeros and positive remaining levels. The checker evaluates the new table in tenths. These numerical triangle totals only test the global edge labels. The [two-pencil bounds](line-pencil-mark-counts.md) impose stronger conditions when one keeps the individual common physical line.
