# Quadratic continuity of the sparse-half minimum

Let the two capacity vectors be nonnegative and have total mass one. Write
$r$ for their $L^1$ distance, with $r\leq1$. Every feasible half of unordered
cost $c$ for the first vector gives a half of cost at most
$c+r/4-r^2/8$ for the second vector. For attained minima this also gives
$|M(w)-M(v)|\leq r/4-r^2/8$.

Clip the given half to the new capacities and let $d$ be its lost mass.
Its surviving mass is $1/2-d$ and $d\leq r/2$. Restore $d$ by proportionally
filling the remaining capacity. Each of the two ordered cross terms is at most
$d(1/2-d)$ and the added ordered self term is at most $d^2$. The surviving
ordered cost is bounded by the original one. Thus the ordered increase is at
most $d-d^2$. The function is increasing on $[0,1/2]$. Dividing by two gives
the unordered estimate. These inequalities apply to every finite adjacency
relation, including an asymmetric relation.

For an old linear radius $a=4(1/50-c)$, an admissible rational increase is
$r=a/(1-a/2)$. The full radius delivered by this argument is
$1-\sqrt{1-2a}$ when $0\leq a\leq1/2$. The six rational endpoints below
come from the original 66 exact five-cycle witness centers in the
[cycle-envelope source](https://github.com/tharunekam/math-work/tree/18bf1c2d/research/math-fleet/workers/w113/notes/vega-uniform/cycle-envelope).

| Original supports | Unordered center cost | Previous radius | Larger rational radius |
| ---: | ---: | ---: | ---: |
| 52 | 1/82 | 32/1025 | 32/1009 |
| 4 | 15/992 | 121/6200 | 242/12279 |
| 10 | 1/112 | 31/700 | 62/1369 |

The same argument applies at every interpolated point for which a center half
has already been constructed, using its attained cost there. The code imports
the existing graph-independent deficit estimate from `AnchorRadius`.

## Triangle-free graphs

Write $a$ for the surviving half, $b$ for the replenishment, $d=\sum b$ and
$A=\sum a$. In a triangle-free graph each neighborhood is independent.
Consequently every edge weighted by $b$ touches the complement of $N(i)$, and
its ordered energy satisfies $B(b,b)\leq2d(d-b(N(i)))$. Multiplication by
$a_i$ and summation gives $A B(b,b)\leq2d(dA-B(a,b))$. When $0<d\leq A$,
nonnegativity and symmetry give
$B(a,b)+B(b,a)+B(b,b)\leq2dA$. At $d=0$, every added term has zero cost.

For half mass and $r\leq1/2$, the unordered increment is therefore at most
$r/4-r^2/4$. The admissible rational radius $a/(1-a)$ gives the following
closed original-graph neighborhoods.

| Original supports | Center cost | Triangle-free radius |
| ---: | ---: | ---: |
| 52 | 1/82 | 32/993 |
| 4 | 15/992 | 121/6079 |
| 10 | 1/112 | 31/669 |

The maximal radius obtained from this inequality is
$(1-\sqrt{1-4a})/2$ for $0\leq a\leq1/4$. The exact arithmetic checker also
tests all 41 triangle-free graphs on four labelled vertices, all 81 vectors
$b$ with integer coordinates in $\{0,1,2\}$, and a mass of $d$ or $d+1$
at each possible survivor vertex. All 26,568 inequalities hold, with equality
in 1,640 instances. A three-vertex triangle with $a=(2,0,0)$ and $b=(0,1,1)$
has ordered increment 10 and twice the mass product 8.

`CycleTriangleRadii.lean` uses the original 66 `CycleRayBalls` certificate
rows and the registered `FlatVega.graph`. The source states the full physical
conclusion `W113Vega13.SparseHalf w`.

The source-bound arithmetic replay also reads the two original registered Lean files, checks the graph on all 2,197 ordered triples, enumerates the 1,287 five-vertex subsets, and recomputes all 66 individual capacity vectors, exact half masses, graph energies, and enlarged radii.
