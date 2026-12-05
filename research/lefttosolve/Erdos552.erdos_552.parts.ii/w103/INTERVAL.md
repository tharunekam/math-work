# A polarity-graph interval for the minimum-degree obstruction

For a prime power q and every order N with q² ≤ N ≤ q²+q+1 there exists a simple four-cycle-free graph of order N and minimum degree at least q−1. Throughout this interval floor(√N)=q. Completing the graph by successively adding any edge that creates no four-cycle preserves its minimum degree. These orders therefore cannot witness the registered saturated degree-deficit statement for any k≥2.

## Proof from the affine graph

Start with F² over a field of q elements. Distinct (x,y) and (u,v) are adjacent when y+v=xu. For each of the q first coordinates u there is one candidate neighbor, and removing a possible loop still leaves at least q−1. For any two distinct points of the same first coordinate, their equations for a common neighbor are inconsistent. For two points of different first coordinates, subtracting the equations uniquely specifies the common neighbor's first coordinate and then its second coordinate. Hence two distinct vertices have at most one common neighbor.

For N=q²+r with 0≤r≤q, choose r different field elements t. For each t add a vertex adjacent to all q old vertices whose first coordinate is t. Two old vertices in one column have at most one common new neighbor and no common old neighbor. Two old vertices in different columns have no common new neighbor. A new vertex and an old vertex have at most one common old neighbor since each old point has at most one neighbor in each column. The new vertices have disjoint old neighborhoods and are pairwise nonadjacent. Thus the enlarged graph remains four-cycle-free, and minimum degree is at least q−1. At N=q²+q+1, add one final vertex adjacent to all q new vertices. It shares at most one neighbor with each old vertex and none with the column vertices. The column vertices now share exactly one neighbor. This completes the interval.

## Generic deletion theorem checked in Lean

The same interval follows by starting with the orthogonal polarity graph of PG(2,q). Its q²+q+1 incidence rows each consist of q+1 different points. Incidence is symmetric, and two distinct rows meet in one point. Fix an absolute point P, so P belongs to its own row. For an explicit model use nondegenerate bilinear form B((x,y,z),(u,v,w))=xw+zu−2yv for odd characteristic and B((x,y,z),(u,v,w))=xw+zu+yv for characteristic two. In both cases P=[1:0:0] is absolute. Distinct points determine distinct polar lines by nondegeneracy.

Delete any prescribed number of points from one through q+1 from P's row, including P. For each survivor its row loses at most one point to the deletion. Suppressing a possible loop loses at most one additional neighbor. Deleting zero points gives the original graph with minimum degree at least q. This proves the same bound for all orders in the interval.

PolarDeletion.lean verifies the generic row-intersection argument, construction of a distinct deletion list of the prescribed length, lower bound on the length of every surviving neighbor list, and exclusion of four-cycles under symmetric incidence. Its assumptions explicitly require duplicate-free rows and intersections of distinct rows of size at most one. The projective plane over F and the affine construction above are paper instantiations. The file uses Lean Std and compiles under Lean 4.33.1.

## Relation to existing work

The canonical reduction Erdos552.erdos_552.parts.ii.R2.H2.R1 gives affine witnesses for N≤q². W18 already used polar-line intersection and deletion in its paper notes, including a binary graph on q²−1 vertices after deleting a full line and its pole (SAME_ORDER_REPAIR_LOCALIZATION.md). Its CONSTRUCTION_BARRIERS.md bounds how far induced deletions can track the square-root scale; for deletions growing faster than q those bounds explain why this construction cannot interpolate between distant anchors. W18's ODD_SLACK_SHARPNESS.md gives other prescribed deletions near q². Earlier work by Parsons and later authors gives exact star Ramsey numbers in selected nearby families. The finite interval argument here makes no assertion of research priority. It leaves the unbounded-deficit question open.

- [Canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/96afaee5bdb1beee8496319c0513faccc76625ed/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.lean)
- [W18 notes](https://github.com/tharunekam/math-work/tree/a0088ed29d4370d0b2885feef83fa4ae3257f398/research/math-fleet/workers/w18/runs/20261204-erdos552/notes)
- [Original asymptotic problem, section 4](https://combinatorica.hu/~p_erdos/1989-32.pdf)
- [Star-quadrilateral survey, sections 2 and 7.2](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile)
