# Extensions of Harborth's eight-point configuration

**Restricted computational theorem.** Among finite sets in the real plane with no three collinear points that contain a set similar to Harborth's eight-point configuration H8 and determine at most ten distinct positive distances, the maximum cardinality is ten. Any such set with an additional point beyond the seed determines at least ten distances. The separate eleven-length argument below extends this consequence through 25 points. Consequently every such set of 8 through 25 points satisfies the global lower bound in Erdős 1082(i). The argument gives no bound of the required order for every larger set and does not cover sets without this particular seed.

## Saturation of the bisectors

In complex coordinates take the four outer sites to be (±1,0),(0,±1), and the inner sites to be (±a,±a) for a=(√3−1)/2. Thus 2a²+2a=1. For opposite vertices of either square the other opposite pair lies on the perpendicular bisector. For adjacent vertices the two vertices of the other square on the corresponding line lie on the bisector. By dihedral symmetry the cross pairs have two types. For (1,0),(a,a) the witnesses are (0,−1),(a,−a). For (1,0),(−a,a) they are (0,−1),(a,a). The squared distances of the first witness to either endpoint are 2, and of the second witness to either endpoint are 4a², by the same identity. Thus every bisector of a pair of seed sites already contains two seed sites. An extra site on that bisector violates the no-three-collinear condition. Each admissible added site therefore sees eight different positive distances to H8.

The four seed squared lengths are 2, 4, 4a² and 8a². With a global palette of at most ten, at most six squared lengths lie outside the four seed lengths, so each additional site must see at least two seed lengths. Any two such lengths occur at different seed centers and differ from one another. Hence the entire admissible search lies in the intersections of pairs of circles about distinct seed points with radii drawn from the known four lengths. This establishes finiteness over the full real plane, with no initial algebraicity assumption on an added site.

## Exact enumeration

The code uses a similar configuration obtained by translating, rotating and scaling the seed. The sites are (0,0),(2,0),(2,2),(0,2),(1,−√3),(2+√3,1),(1,2+√3),(−√3,1). Its four squared lengths form the set D={4,8,8+4√3,16+8√3}. The program checks all seed triples and all bisector witnesses directly.

Fix two centers A,B and an ordered pair of distinct seed squared lengths a,b. Write v=B−A, g=v·v, X=g+a−b and U=4ga−X². Let v⊥ be the counterclockwise quarter-turn. All noncollinear plane intersections are precisely

\[
 q=A+\frac{Xv+\epsilon\sqrt U v^\perp}{2g},\qquad U>0,\quad \epsilon\in\{-1,1\}.
\]

All coefficients before the indicated square root are in Z[√3]. To test a line or a squared length equation, the program tests C+E√U=0 by checking both opposing signs and C²=E²U. The order of an element a+b√3 is determined by integer signs and squares. This removes both false solutions of a squared equation and reliance on numerical tolerance.

There are 560 signed intersections of positive height before testing lines through seed pairs. The no-three-collinear test with existing seed pairs leaves 144 admissible sites. Each sees exactly two squared lengths from D and six distinct new ones. The program accounts for repeated descriptions by retaining the lexicographically first pair of old-length centers. A site with h old hits has exactly binom(h,2) descriptions, checked as a separate count. No site has h≥3.

If a configuration uses at most ten distances, all its added sites must realize the same six new values. Two candidate values in possibly different quadratic extensions have the forms (c+e√U)/g and (h+f√V)/k. The difference after clearing positive denominators has the form A+B√U+C√V. Before squaring to remove √V, the code checks the sign of A+B√U against −C. The squared equation then involves a single radical. This exact comparison partitions the 144 sites into 18 groups of size eight. As a separate upper-bound check, rational intervals with integer outward rounding distinguish 18 disjoint clusters of sums of the six new squared lengths, with eight records in each. That check does not use equality of mixed radicals.

Every group is one orbit of the eight symmetries of the seed. The symmetries preserve its six new lengths, and every admissible site lies off the four reflection axes, each already containing two seed points. Consequently each orbit has eight members and exhausts its group. Within a group, use coordinates centered at (1,1) and multiplied by 2g. Sign changes and interchange of coordinates generate the eight orbit points in a single field Q(√3,√U). For every pair the program checks its squared length against the known ten and tests the two sites against every seed point for collinearity. For every retained subset it tests its three-site determinants exactly. Thus this last stage both attains and bounds the maximum.

| Maximum number of mutually compatible added sites | Number of groups |
| ---: | ---: |
| 1 | 11 |
| 2 | 7 |

For an explicit ten-site witness in the scaled coordinates, append q=((1+√7)/2,(1−√7)/2) and its clockwise quarter-turn about (1,1), namely q′=((1−√7)/2,(3−√7)/2). Their common pinned palette is one of the two-site groups, and the squared distance qq′ is 8. The seven realizable two-site groups give the lower bound of ten sites. The eighteen group maxima give the matching upper bound. Replay with `python research/theory/harborth_old_hits.py`. The companion JSON stores the full count summary. The result is a computational mathematical proof argument using Python integer arithmetic; it has not been formalized in Lean.

## Eleven lengths

Under a total budget of eleven squared lengths, every added site sees either one or two old lengths. The computation establishes an upper bound of four sites in the two-old class. Its members each see six of the seven allowed new lengths. Distinct six-length pools would therefore share at least five members. Among all 153 pairs of different pools, 128 pairs have empty intersection and the other 25 have intersection size two. Consequently all two-old sites belong to one eight-member orbit. Within that orbit, every realization can afford at most one additional length beyond the four old and six common new values. An exhaustive test of all subsets, counting exact distinct new inter-site lengths, gives maxima two in eleven pools and four in seven pools. The point and pair collinearity tests remain in force.

The one-old moment reduction was supplied by the coordinating researcher and independently checked here. This note reports collaborative research and makes no priority claim. Return to the centered outer-radius-one coordinates, put ρ=2−√3 and R=|q|², and write D={2,4,2ρ,4ρ}. The first three power sums of the eight squared distances at q are

\[
 p_1=8R+4(1+ρ),\quad p_2=8R²+16(1+ρ)R+4(1+ρ²),
\] 
\[
 p_3=8R³+36(1+ρ)R²+36(1+ρ²)R+4(1+ρ³).
\]

These follow by summing the cosine terms over each square. All one-old points see the identical seven fresh lengths. If their old contributions are c,d then p_j(R')−p_j(R)=d^j−c^j. For c≠d, the first two equations give R'=R+(d−c)/8 and R=(9c+7d)/16−(1+ρ). Substitution in the third gives the necessary equation

\[
21(c-d)^2-128(c+d)(ρ+1)+128ρ²+1024ρ+128=0.
\]

For D in the displayed order, the six unordered distinct choices give the following coefficient pairs in the basis (1,√3), in lexicographic pair-index order: (852,−768), (336,−168), (−540,272), (−516,256), (−1728,864) and (−3252,1968). None vanishes. This is an exact calculation using ρ²=4ρ−1. Thus the old length is constant over the one-old cohort. All eight pinned distances now form a common multiset, so the moment argument below puts the entire cohort in a single orbit of size at most eight. Combining it with the upper bound four for the two-old cohort proves that an eleven-length set containing H8 has at most 20 points. In particular every such set on 8 through 25 sites obeys the global lower bound. I have not established that 20 is sharp, or that the lower bound holds once the number of sites reaches 26.

## A separate moment argument for eight lengths

There is also an analytic bound if the total palette has exactly eight. Let q be any added site. It sees the full palette against the seed S. Since the centroid of S is zero, the sum of its eight squared distances is 8|q|²+Σ|s|². Thus all admissible q have the same radius R. For fixed R, expand the sum of fourth powers of the eight squared distances

\[
 \sum_{s\in S} (R^2+|s|^2-q\bar s-\bar q s)^4.
\]

Terms with angular frequency different from 0 or ±4 vanish under the quarter-turn symmetry of S. The coefficient of q⁴ is Σ over s of the fourth power of the conjugate of s, equal to 4(1−r⁴) for inner circumradius r=√2a. Its conjugate is the coefficient of the conjugate of q⁴. Both are real and nonzero. At positive R this sum therefore fixes cos(4 arg q), leaving at most eight q on the circle. The center is excluded by the bisector condition. The exact enumeration above gives a stronger conclusion for eight lengths, but this independent argument illustrates how the plane geometry constrains a common pinned palette.
