# A polygon-sector bound for four-point lines

If $n\ge14$ points in the real projective plane have at most four on each line, then their number $t_4$ of four-point lines satisfies
$$
 1110t_4+846\ \le\ 79n(n-1).
$$
In particular the quadratic coefficient is at most $79/1110=1/14-1/3885$. The new local observation concerns opposite edges of a quadrilateral whose four vertices are double intersections, and the regular sectors that can surround a run of double-to-double edges. The required straight-grid obstruction has an elementary coordinate proof. [SQUARE-GRID-OBSTRUCTION.md](SQUARE-GRID-OBSTRUCTION.md)

## The arrangement and its square chambers

Dualize the original points to $n$ distinct projective lines. Let $t_i$ count vertices incident with $i$ lines, and $F$ count chambers. Every arrangement line contains at least $\lceil(n-1)/3\rceil\ge5$ distinct vertices. The arrangement is essential, and each chamber closure is a genuine polygon. For instance, signs of the defining linear forms lift a closed chamber to a pointed convex polyhedral cone in three dimensions. Its polygon therefore has distinct corners and distinct supporting side lines. Euler's formula on the projective plane and pair counting give
$$
 D:=\sum_{\text{nontriangular }P}(\deg P-3)=t_2-t_4-3,\qquad
 F=4t_4+D+2t_3+4,\qquad
 n(n-1)=14t_4+2D+6t_3+6.
$$

Call a triangle regular if its corners have multiplicities $2,4,4$. A good square is the union of four regular triangles incident with the same double center. All four outer vertices are distinct. Opposite rays on one arrangement line from the center cannot have the same neighboring vertex, because that line contains at least five vertices. Rays on its two distinct arrangement lines cannot have a common second intersection. The square sides are single arrangement edges joining quadruple vertices. Let $G$ count good squares, and let $U$ count sides of good squares with no good square on the other side.

We use $8G\le30U$. To see this, start with any of the eight oriented frames of any good square, identifying it with the bottom left cell of a model four-by-four array of squares with diagonals. Cross its sides following a fixed spanning tree: traverse the first row from left to right, enter each new row through its leftmost cell from below, and traverse that row from left to right. If all fifteen crossings lead to good squares, the untraversed joins in the model also match. When a cell above the first row is reached from its left neighbor, at its lower left corner the upper-left, lower-left, and lower-right squares already provide six consecutive triangular sectors at their common quadruple vertex. A good square across the prescribed side of the upper-left square uses the remaining two and shares its full edge with the lower-right square. The edge on that ray is unique up to its next arrangement vertex. This inductively transports the entire four-by-four array, preserving the opposite rays of each straight arrangement line. The five marks on a model row or column follow four consecutive edges on an arrangement line with at least five vertices, so those five marks are distinct. Different parallel model lines are distinguished on a common transversal, and row and column lines are distinct since they meet in different germs at their grid intersection. The diagonal triples of the developed grid are collinear. The elementary five-by-five obstruction therefore contradicts the at-most-four-lines cap.

There is consequently a first failed crossing. Its position has fifteen choices. Once its oriented boundary side is specified as a side of the good predecessor square, exactly two frames identify the requested model direction with that side. The tree path from that predecessor back to the initial framed square reverses uniquely through good-square joins. Thus at most $30U$ initial frames fail in all, proving the packing bound.

## Polygon counts and spoiled double vertices

Let $B$ be the sum of all irregular chamber degrees and $C$ the total number of double corners on these irregular chambers, each counted with its face. A regular triangle whose double vertex is not a good-square center is called spoiled. There are $r$ such triangles. Counting all double corners and all chamber degrees gives
$$
 B+8D+24=3C+6t_3,\qquad 3F+D=12G+3r+B .
$$
For the first identity the total number of regular triangles is $4t_2-C$, while the number of irregular chambers is $(B-D)/3$.

In the following counts a polygon means a nontriangular chamber. For a polygon $P$ with $d$ edges, assign the following counts.

- $c$ for its number of double corners.
- $p$ for its sides of type DD (both endpoints double).
- $t$ for those DD sides whose opposite chamber is triangular.
- $a$ for its corners whose double vertex has exactly one irregular sector.
- $e$ for its corners flanked by two DD sides.

Use $C_P,A,T,a_*,E$ for the respective sums of $c,p,t,a,e$ over all polygons. An arrangement edge with two double endpoints cannot have triangles on both sides. If both chambers were triangles, both third vertices would be the unique intersection of the other lines through the edge endpoints. At a double endpoint, the two different rays of its other line would reach this same next vertex, contradicting the five-vertex lower bound on that line. Consequently $T$ counts all DD-side occurrences on triangular chambers.

An irregular double sector that is the only one at its center must belong to a polygon. Each bounding edge borders a regular triangle on its other side, hence its far endpoint is quadruple. If the sector itself were triangular, its three corners would be $2,4,4$ and it would be regular. Thus the two polygon boundary neighbors of every $a$-corner are distinct non-double vertices. In particular, orient the polygon boundary cyclically: each DD side starts at a double corner, and no such side starts at an $a$-corner. Hence $p+a\le c$.

The following three inequalities provide the global charges:
$$
\begin{aligned}
 U+2C&\le B+A+T+r,\\
 C&\le C_P+2T+6t_3,\\
 r+E&\le C+2a_* .
\end{aligned}
$$
For the first, there are $B-2C+A+T$ irregular side occurrences whose endpoints are both non-double. In counting $2C$, a DD occurrence was counted twice; the total number of DD occurrences on irregular faces is $A+T$. A good-square boundary side either borders one of these irregular side occurrences or the unique quadruple-to-quadruple side of a spoiled triangle.

For the second inequality, a triangle with two double corners has one DD edge, and one with three has three DD edges. Their double corners are charged at cost at most two per DD edge. An irregular triangle with exactly one double corner contains a triple vertex, giving at most $6t_3$ further double corners.

For the third inequality, consider a spoiled double center and let $k$ of its four cyclic sectors be irregular, with $1\le k\le4$. It supplies $4-k$ spoiled triangles and $k$ irregular double corners. A counted $e$-corner at this center is itself irregular; its two neighboring sectors are also irregular since each sees a DD edge. For $k=1,2$ there are no such corners; for $k=3$ there is at most one, the middle of the unique run of three irregular sectors; for $k=4$ there are at most four. Thus $4-k$ plus the counted corners is at most $k+2\mathbf1_{k=1}$ in every case. Summing proves the claim.

## Four-sided and five-sided polygons

For each polygon,
$$
 32c+79t+15p+32a\ \le\ 282(d-3)+16e. \tag{1}
$$
We have $t\le p$, $p+a\le c$, and $c\le d$. Consequently the left side is at most $126c-62a\le126c$. Also $2p\le c+e$, by counting the ends of DD edges at double corners, and $2c\le d+p$, by counting all side ends at double vertices. A nonconstant cyclic word of double and non-double vertices has a transition from double to non-double, so $p<c$ when $0<c<d$.

If $d\ge6$, $126c\le126d\le252(d-3)$ proves (1). For $d=5$ and $c\le4$, $126c\le504<564$. For $d=c=5$, each side is DD, every corner is flanked by two DD edges, and $a=0$. Even when all five neighbors are triangular, the left side minus $16e$ is at most $32\cdot5+79\cdot5+15\cdot5-16\cdot5=550<564$.

Suppose $d=4$. For $c\le2$, the left side is at most 252. For $c=3$, the unique non-double corner rules out $a>0$ since an $a$-corner needs two different non-double neighbors. The three double corners form one run: $p=2$ and $e=1$. The left side minus $16e$ is at most $32\cdot3+79\cdot2+15\cdot2-16=268$.

Finally consider an all-double quadrilateral $P_0P_1P_2P_3$, in cyclic order. Triangular neighbors across the opposite sides $P_0P_1$ and $P_2P_3$ would both have third vertex $J=(P_3P_0)\cap(P_1P_2)$. The two sides determining $J$ are distinct as supporting lines, and $J$ is distinct from the four double corners. Along the line $P_1P_2$ the exterior rays at $P_1$ and $P_2$ would then each end at $J$. As $P_1P_2$ itself is an edge, this would give just three vertices on that whole projective line. Hence neither pair of opposite sides can both have triangular neighbors, so $t\le2$. Here $c=p=e=4$ and $a=0$. The left side minus $16e$ is at most $32\cdot4+79\cdot2+15\cdot4-16\cdot4=282$, giving (1).

## Elimination and the coefficient

Combine $8G\le30U$ with the face formula and the seam inequality. Substitute $r\le C+2a_*-E$ and then $B=3C+6t_3-8D-24$ to obtain
$$
 F\le32C+15(A+T)+32a_*-16E+92t_3-123D-368 .
$$
Using $C\le C_P+2T+6t_3$ and summing (1), whose right-hand defect sum is $282D$, gives
$$
 F+368\le159D+284t_3.
$$
The exact expression for $F$ now gives $4t_4+372\le158D+282t_3\le158(D+3t_3)$. Multiplying the pair-counting identity by 79 yields $1110t_4+846\le79n(n-1)$. Finally $1110-14\cdot79=4$ and $4\cdot3885=14\cdot1110$.

The companion stock-Lean file checks the four-sector enumeration, the polygon inequalities from their explicit cyclic and geometric constraints, summation and the final implication. The straight-line arrangement, forbidden-grid and adjacency arguments above provide its geometric inputs. [PolygonSectors.lean](deletion/PolygonSectors.lean)
