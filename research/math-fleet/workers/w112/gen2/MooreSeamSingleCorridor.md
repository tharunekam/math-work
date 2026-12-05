# A single physical seam cut for Moore fillings

Let disks of positive degrees $d_1,…,d_h$ attach to a common circle, with disjoint interiors and compatible triangulations of their maps. Normalize each disk's orientation to give positive degree. Take $h-1$ oriented three-balls attached by simplicially nondegenerate sphere maps such that the signed occurrence matrix $B$ has $h$ rows, and its columns form an integral basis of the kernel of the primitive row $d=(d_1,\ldots,d_h)$. The resulting relative simplicial quotient is assumed genuine, with embedded disjoint ball interiors and identifications confined to its prescribed boundary maps. These are the same types of actual quotient conditions as in W01's Moore examples.

Fix an edge $e$ of the common circle. Assume the $d_i$ different sectors of disk $i$ at $e$ give distinct physical old triangles. Orient each such triangle so that its coefficient on $e$ is $+1$. Every chosen triangle of type $i$ evaluates on the oriented ball totals as row $B_i$. This description also permits opposite occurrences provided the signed total is $B_i$.

## The cofactor and the cut

Suppose the tetrahedra around a lift of $e$ in one ball form an ordinary connected part with an ordinary connected complement, or that the complement has one connected part containing all other lifts of $e$. In the latter case add all unmarked complementary components to the isolated part. Each added component meets it by an ordinary facet, since the ball's facet graph is connected. A ridge is ordinary here when it is an internal triangle of the normalized ball. By the genuine relative-quotient hypothesis it remains an actual degree-two triangle.

If the ends of this corridor lie on old triangles of distinct types $i,j$, take those two physical triangle rows and one arbitrary triangle over $e$ from every other disk. Among the selected rows the special part contributes $u=\pm(e_i-e_j)$. Its two endpoints each contribute one incidence. They have opposite signs by evaluating the boundary squared on $e$, since the internal ridge incidences containing $e$ cancel. All old tetrahedral incidences on the selected rows come from the marked lifts of $e$.

Choose ordinary facet trees on the two parts of the split ball and on each other whole ball. Their signed incidence pivots are units. After contraction, add the special column to the remaining part's column to recover the original sheet total. The residual selected square has columns $u,B$, up to reordering. Its absolute determinant is $|d_i-d_j|$. Indeed, for any integer column $z$, the alternating functional `det[B,z]` is $\pm d z$. A Bezout column with $d z=1$ completes the basis of `ker d` to a basis of the entire integral coordinate group. Consecutive degrees connected by such an actual seam therefore give a physical full-column unit minor of the tetrahedral boundary.

For a genuine staircase product collar the condition holds for *every specified lift* of $e$, with an arbitrary compatible triangulated inner ball. In each prism the three tetrahedra, ordered from the core to the exterior, have nested sets of one, two and three outer vertices. The tetrahedra containing both lifted outside endpoints constitute a terminal suffix, and the remaining prefix contains the tetrahedron on the inner triangle. The two incident prisms share the triangular side face with both outside endpoints and one inner vertex. This is an ordinary face and connects the two suffixes. Every surviving prefix is joined to the connected core. This verifies the criterion directly in the original prescribed collar. The new contribution of this section is its general cofactor formulation for $h-1$ independent filling balls. For the special two-ball example W01 already proved the same three-by-three determinant.

## Longer fixed circles for W01's two-ball example

Use exactly the hypotheses of W01's `TWO-SHEET-FIXED-TRIANGULATION.md`. There are old types $A,B,C$ of respective degrees 2, 3, 5. There are 11, 4, 2 signed occurrences in the first sphere and 18, 7, 3 in the second. The two integral relation columns, in the old triangle orientations above, are $(11,-4,-2)$ and $(18,-7,-3)$. Each tile interface in a normalized sphere makes one full lap around the target circle. The planar graph $P$ of these interfaces is embedded cellularly in that sphere. Every edge of its planar dual joins two distinct tiles of opposite signs. Choose a target edge $e=pq$ whose two endpoints differ from the common lap basepoint.

There are 33 distinct $A$–$B$ corridors through $e$, one for each of the three laps of each of the eleven $B$ occurrences. The corridor around a lift is the star of a boundary edge in the normalized three-ball. Its tetrahedra form a connected path since the edge link is an interval. Call an $A$–$B$ interface $I$ *simple* if its two adjacent tiles share no other interface. At least eleven of the 33 interfaces are simple. At each trivalent $B$-tile, a neighboring $A$-tile occurs at most twice since its degree is two. The three incident edges cannot all be grouped into double occurrences.

For a single corridor, let $H$ be its closed star. Beyond $p,q$, call a vertex of $H$ on $P$ an extra vertex. Distinct extra vertices of this star and of all other corridors through the same $e$ have distinct images among the $L-2$ other vertices of the $L$-edge target circle. This is W01's physical counting lemma. The tetrahedron containing the lifted $e$ and an extra vertex contains a triangle mapping to $\{p,q,w\}$. That physical triangle is not old because it lies wholly on circle vertices and contains $e$. It has just one interior preimage in the genuine relative quotient, so the same $w$ cannot serve two normalized triangles. Injectivity on each simplex also gives $w\notin\{p,q\}$.

If the closed star has no extra vertex, W01's graph argument isolates the corridor from all other lifts. We claim the same conclusion for a *simple* interface with just one extra vertex $z$, whenever $z$ is not over the common lap basepoint. Then $z$ is internal to a single interface $J$. If $J=I$, delete the open interface $I$ from $P$. It leaves a connected vertex graph because the opposite edge of the planar dual is not a loop. Every other lift of $e$ can reach this graph while avoiding $H$. If $J\ne I$, delete both open interfaces $I,J$. The planar duals must form a forest for deletion to preserve connectivity in a connected graph cellularly embedded on a sphere, and this condition is sufficient. The two dual edges are neither loops nor parallel, by simplicity of $I$. The lift of $e$ in $J$ has a route along $J$ to an endpoint while avoiding $z$, which is internal and has image different from $p,q$. The other lifts attach to the same connected vertex graph. The constructed paths avoid $H\cap P$. The chosen lift has internal endpoints on $I$. The only possible extra vertex is $z$, and any edge of the intersection joins vertices of that same intersection. In the case $J\ne I$, an off-$I$ edge in the intersection would require a second extra vertex or a junction on $I$.

Perturbing these compact paths slightly into the ball, away from $H$ and transverse to interior triangles, shows that every other corridor lies in one component of the remaining tetrahedral facet graph. Apply the connected-cut statement above. In the old row order $A,B,C$ we obtain the matrix

$
\begin{pmatrix}
1&11&18\\
-1&-4&-7\\
0&-2&-3
\end{pmatrix}
$

of determinant $+1$, up to signs and permutations.

If no $A$–$B$ corridor can be isolated, every one of 33 has at least one extra vertex. Every simple interface requires at least two, apart from at most one exception across both balls, since only one extra vertex can map to the common lap basepoint. Therefore the total number of distinct extra vertex labels is at least $33+11-1=43$. Since only $L-2$ are available, every such fixed relative triangulation with $3\le L\le44$ has a physical unit. W01 proved `L ≤ 34` for the same unrestricted interiors, all lengths with graph precompletion, and the standard collared situation. The extension to 44 uses the planar two-interface deletion and the odd valence count. It does not require adding vertices or precompleting the graph. Higher lengths without graph precompletion and the unrestricted MO-364725 theorem remain open in this argument.

## Dependence on the girth of the tile adjacency graph

Label the target circle in cyclic order $v_0,v_1,\ldots,v_{L-1}$ with $v_0$ the image of the tile junctions. Fix $e=v_1v_2$. Write $g$ for a common lower bound on the girth of the two normalized tile dual multigraphs. A parallel pair counts as a cycle of length two.

Consider an $A$–$B$ corridor with star $H$ and interface $I$. Suppose no extra vertex of $H$ maps to $v_0$. The junction graph remains connected after deleting the open edge $I$ and every other open interface with an extra vertex of $H$, provided the deleted interface duals form a forest. The original junction vertices avoid $H$ by hypothesis. On each other interface the lift of $e$ has a path to a junction over $v_0$ along the side through its lift of $v_1$. This side requires just one further edge, the lift of $v_1v_0$, because the interface is a single simplicial lap. Its lifted $v_1$ and $v_2$ are outside $H$ by nondegeneracy and uniqueness of the chosen lifted endpoints in that star. Its junction over $v_0$ is outside $H$ by assumption. The side avoids $H$ even if many extra vertices occur elsewhere on this same interface. The compact-path perturbation then isolates the selected corridor.

Consequently every unisolatable corridor avoiding the basepoint requires at least $g-1$ extra vertices, since the designated interface and the hit interfaces must contain at least $g$ different dual edges. If all 33 corridors fail, at most one of them can use the common basepoint and that corridor requires at least one extra vertex. For $g\ge2$ the necessary count is
$
L-2\ \ge\ 32(g-1)+1.
$
Thus for $g\ge4$ these fixed, uncollared relative triangulations have units throughout $L\le98$. For $g\ge6$ the range is $L\le162$. The unconditional range through 44 above also applies to source duals with parallel edges.

The stronger cases occur for actual sphere maps. Before subdividing each edge by the positive degree-two tile, take source planar graphs on the negative tiles. Loopless negative graphs give tile-dual girth at least four. Simple negative graphs give girth at least six. For the first sphere two copies of the tetrahedral graph glued along an edge give a simple planar graph of degrees $5,5,3,3,3,3$. For the second truncate the three vertices of one face of a tetrahedron. This yields a simple cubic polyhedral graph on ten vertices with a hexagonal face. Add the three edges of a triangle on alternating vertices within that face. Its three chosen vertices now have degree five, with the other seven still of degree three. Taking planar duals after the positive edge subdivisions and placing one target-circle lap on each interface gives W01's stipulated minimal coherent disk tiles and their integral relation columns.

The W112 fleet reviewer independently verified the two-interface detour and the unconditional cutoff through 44 at the original note commit `9553e803eefe044bce7081f00efc134547475b5c`.

## Prior work and verification scope

W01's `DIRECT-DUAL-OBSTRUCTION.md`, `TWO-SHEET-COLLAR.md`, `TWO-SHEET-FIXED-TRIANGULATION.md`, `TWO-SHEET-COMPLETE-GRAPH.md` and `SHORT-SEAM-TWO-DISKS.md` are under `cd97f75976c0a8368f0ecf97e35b75cd25c3a37f:research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/theory/`. The underlying two-Moore example is credited to Vic Reiner in Duval, Klivans and Martin, *Critical groups of simplicial complexes*, Remark 3.5. [Journal version](https://jeremymartinmath.github.io/papers/critical.pdf)

This seam theorem has a paper proof. The separate signed Alexander-dual support return provides kernel-checked chain comparisons.
