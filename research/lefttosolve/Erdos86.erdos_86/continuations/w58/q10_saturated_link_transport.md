# A necessary local profile for the unresolved ten-dimensional case

Let H⊂Q₁₀ have square totals 0,1,3 and be ordinarily square-saturated:
each missing edge has a three-edge detour. Suppose there is an empty
square. Write S for its empty support, the set of vertices x on an empty
square; b(x) is the number of such squares, d(x) the retained degree, and
L_x the graph on directions joining two when their square at x is empty.
Write h(x) for the number of nonisolated vertices of L_x. A used direction
is missing at x and leads to another vertex of S.

**Conclusion.** At least one fifth of S has L_x isomorphic to K₃,₃ after
discarding isolates. More precisely, if L_j counts these vertices of
retained degree j, then
\[
 |S|\le\tfrac74(L_2+L_3)+5L_4.
\]
At least one vertex of S has a link with twelve or more edges, and at least
one K₃,₃-link vertex has retained degree four. These are necessary
conditions, not an exclusion of saturated examples in Q₁₀.

We use the established finite link consequences: h≥6; every used link
direction has link degree≥3; the neighborhood of a degree-three link
direction is independent; and h=6 forces precisely K₃,₃. Also 2≤d≤10−h.
If h≥7, then b≥12. Indeed, h≥8 gives this by handshaking. If h=7 and
b≤11, the sum of link degrees is even, at least21 and at most22. Thus
b=11 and there is one vertex of degree four and six of degree three. Its
four neighbors are independent (two adjacent neighbors together with it
would form a triangle through a degree-three vertex). Each of these four
needs at least three neighbors among the three remaining vertices, forcing
at least twelve edges, a contradiction. Thus the low class h=6 has b=9,
and the high class h≥7 has b≥12 and retained degree d=2 or3. The letters
“low” and “high” here refer only to number of used directions.

For x∈S let o(x) be the number of retained edges from x to the complement
of S minus the number of missing cube edges from x to this complement.
The signed cube adjacency A and the empty-diagonal graph B satisfy
Ab=Bt, where t=2d−10; all B-rows outside S vanish. Summing this equality
over exterior vertices and interchanging the endpoints of each edge gives
the exact cancellation
\[
                      \sum_{x\in S} b(x)o(x)=0.                 \tag{1}
\]
No regularity of the exterior is assumed.

Assign each missing direction at x to one of its retained detour axes.
Each assigned direction contributes a different retained edge at that
retained-axis neighbor in addition to the shared edge. Thus a class of
size k provides a neighbor of retained degree at least k+1. For every
empty link edge, its endpoints have disjoint sets of possible detour
labels (otherwise three rungs over an empty square would be present).
In particular when d=2 the labels form a proper two-coloring of L_x;
since its minimum positive degree is three, each color class among the
used directions has size at least three.

At a high vertex of degree two, at most 10−2−7=1 missing edge can leave S.
Among eight assigned missing directions some class has size at least four.
Its retained neighbor has degree≥5, hence is outside S because d≤4 on S.
Therefore o≥0. If this high vertex has no retained neighbor in the class
counted by L₄, both retained neighbors are outside: each has degree≥4
by the two-color observation, and all degree-four vertices in S have h=6.
In this case o≥1. At a high vertex of degree three, all seven missing
directions are used, hence none goes outside S and o≥0. One detour class
has size at least three, yielding a neighbor of degree≥4; again o≥1
unless a retained neighbor is counted in L₄.

At a low degree-two vertex, at least one retained edge leaves S by the
eight-into-two count, and at most two missing directions are unused, so
o≥−1. At low degree three there is at most one unused missing direction,
giving o≥−1. At low degree four all six missing directions are used, so
o≥0.

Let A₀ be the high vertices having no retained neighbor counted in L₄,
and A₁ the other high vertices. Then (1) implies
12|A₀|≤9(L₂+L₃), and counting retained edges incident to the degree-four
vertices gives |A₁|≤4L₄. Adding the low population proves the stated
inequality and the one-fifth proportion.

If no degree-four vertex occurs in S, the preceding estimates improve to
o≥0 even on all low vertices. With d=2 the two retained neighbors each
have degree at least four and are exterior, balancing at most two omitted
exits. With d=3, one retained neighbor has degree at least four and is
exterior, balancing at most one omitted exit. Every high vertex would
have o≥1, impossible in (1).

## The case where every link is K₃,₃ is impossible

Suppose b=9·1_S and put s=A1_S. Each nontrivial B-component is
9-regular. Commutation gives Bs=9s, so s is constant on each such component
by the maximum principle; on the exterior it vanishes, since B has zero
rows there. Also 9s=Ab=Bt. At a vertex of S this is a sum of nine even
integers t∈{−6,−4,−2}, so s, an integer, belongs to {−6,−4,−2}.
If s equals the smallest or largest value on one B-component, the average
of neighboring t-values forces all t there to equal that same value.
At every x∈S, all six used neighbors x^i have the same s-value h:
whenever ij belongs to its connected link, x^i and x^j are joined by B.

We have A²1_S=28·1_S and consequently ||s||²=28|S|. Some x has s(x)=−6,
as otherwise all squared entries on S would be at most 16. At such a
vertex t(x)=−6 and d(x)=2. At least one retained edge leaves S by the
eight-into-two detour count. The six used directions are all omitted and
internal. As s(x)=−6, the four remaining directions must have equal
numbers of internal retained and internal omitted edges; both numbers are
zero or both are one. If zero, (As)(x)=−6h cannot equal 28. Otherwise,
write z,w for the internal retained and omitted neighbors respectively.
The identity
\[
                  28=-6h+s(z)-s(w)
\]
with values in {−6,−4,−2} forces h=−4, s(z)=−2 and s(w)=−6.

Now t(z)=−2 and d(z)=4. Its six missing directions are all used and
internal. The value s(z)=−2 then forces all four retained directions to
be internal as well. With h' the common s-value across its used neighbors,
\[
             28=-6h'+\sum_{u:\,zu\ {\rm retained}}s(u).
\]
The right side is at most 36−8=28; equality requires h'=−6 and all four
retained neighbors to have s=−2. This contradicts the retained edge zx,
since s(x)=−6. Thus some high link occurs, and the preceding conditional
all-K₃,₃ statement also shows that some degree-four vertex occurs in S.
Such a degree-four vertex necessarily has a K₃,₃ link.

For perspective, the one-fifth estimate is not an asymptotic assertion or
a construction, and K₃,₃ at one vertex is consistent with the six-axis
local detour checks. Actual global consistency in Q₁₀ is not decided here.


## A weighted degree-two bound

For every x, Cauchy's inequality on its B-neighbor set gives
(Bt)_x² ≤ b_x Σ_{y∼_B x}t_y². Summation, Ab=Bt, and A²=10I+2B give
\[
 \sum_x (Bb)_x t_x^2\ \ge\ 10\sum_x b_x^2+2b^{\mathsf T}Bb
 \ \ge\ 28\sum_x b_x^2,\qquad
 \sum_x (Bb)_x=\sum_x b_x^2 .
\]
Here the second inequality uses b≥9 at both ends of every B-edge.
The signed degree has square 36 at degree two, 16 at degree three, and 4
at degree four. The (Bb)-weighted fraction of degree-two vertices in S is
therefore at least 3/5. Choose one detour label at x for each used direction.
These labels properly color the link with at most d colors on at most
10−d vertices. For d=2 its edge count is bounded by 4·4=16; for d=3,
the largest complete tripartite edge count on seven vertices is
3·2+3·2+2·2=16; at d=4 the link has nine edges. Hence
81≤(Bb)_x≤256 on S. If N₂ is the degree-two population, the inequalities
256N₂/(256N₂+81(|S|−N₂)) ≥ 3/5 imply N₂/|S|≥243/755.

## Exact limitation of the degree/link pair-marginal method

The companion integer checker gives a feasible solution of one explicit
finite relaxation. Its six types and weights, before dividing by 613,
are:

| Type | d | b | used axes | weight |
|---|---:|---:|---:|---:|
| L2 | 2 | 9 | 6 | 292 |
| L3 | 3 | 9 | 6 | 72 |
| L4 | 4 | 9 | 6 | 61 |
| H2 | 2 | 12 | 7 | 12 |
| X6 | 6 | 0 | 0 | 144 |
| X8 | 8 | 0 | 0 | 32 |

The low labels use K₃,₃ and the high label uses the compatible local link
type K₃,₄. These are population *weights*, not 613 purported vertices in
a ten-cube. The three symmetric arrays R, M and B in the checker specify
the directed endpoint incidence masses of retained edges, omitted host edges
and empty diagonals. A diagonal entry is a directed endpoint count, not
an unordered count. The source and the JSON receipt list every nonzero
entry; unlisted entries are zero.

In addition to nonnegativity and symmetry, every row has exactly its
degree, omission and empty-incidence marginal. The exact integral row
identities are
\[
 \sum_j(R_{ij}-M_{ij})b_j=\sum_j B_{ij}t_j,\qquad
 \sum_j(R_{ij}-M_{ij})t_j=(10+2b_i)w_i .
\]
These are Ab=Bt and At=10+2b **summed over the root type**. The checker
also enforces the distinct used missing neighbors in S; available detour
slots at retained neighbors; the maximum detour class and both required
color classes at a degree-two root; all exterior signed row inequalities
used in the one-fifth proof; total two-path supply; and the global signed
second moment. Both upper and lower Jensen estimates for the exact
signed-square energy are imposed, including the degree-two fraction.
For the upper Jensen check the two sides are 1,026,756 and 1,022,652.
All calculations are on integers, with denominators cleared where needed.

There is a concrete reason these tables cannot be an actual graph.
The *pointwise* identity Ab=Bt in even dimension requires every vertex
to have an even number of neighbors of odd b, because t is even and
both signs are congruent to one modulo two. At an L3 root of this table
all retained neighbors have odd b. All its nonodd neighbors are omitted
edges to H2 or to an exterior vertex. Each L3 root has at most one exterior
omission since six of its seven missing directions are used. Thus each
exterior omission at L3 requires at least one H2 omission at that same
root to restore even parity. The table has 24 exterior omissions and only
12 H2 omissions at L3. Its summed row identities do not see this
contradiction.

This separates what the relaxation proves from what it leaves open:
these pair marginals and moment inequalities alone are consistent, but
per-vertex joint neighbor data already exclude this particular witness.
Other information omitted from the relaxation includes actual four-corner
face configurations, shared axes and detours across different roots,
and realization on the 1,024 distinct vertices of Q₁₀. There is no
inference about existence of a global graph.


### A stronger pointwise-identity control

One can also retain all *integer neighbor counts at each individual star*
before averaging. In a separate witness with the same six vertex types,
each of 30 weighted atoms specifies its root type i and three lists of six
nonnegative integers: the retained, omitted and empty-diagonal neighbor
counts by type. Every atom separately satisfies its three degree counts,
Ab=Bt, At=10+2b, both resulting parity conditions, and the required number
of used missing axes going into S. An exhaustive constant-size assignment
at the atom checks that its 10−d missing directions can be placed into
the d retained detour-axis classes within the capacities d(neighbor)−1;
for the two parts of its chosen complete bipartite link, the available
class labels are disjoint. This checks a necessary grouping condition,
not the existence of actual detour squares.

The weighted endpoint counts of all three relations are symmetric. In
contrast with the coarse marginal witness, the full identity
\[
                 \|Ab\|^2=10\|b\|^2+2b^{\mathsf T}Bb
\]
is checked exactly, on both sides equal to 1,261,707,632,640 in the
chosen common integer scaling. The total weight is 801,478,848, of which
541,900,800 belongs to S. The six populations, in the order of the table
above, are (328260096,184829184,15264000,13547520,213059964,46518084).
See the complete 30-atom table in the companion star checker.

A genuine cube realization is still excluded for this particular witness.
For u the indicator of the exterior type X6, Bu=0, so the operator
identity would give ||Au||²=10||u||². The atom data instead give
2,434,127,826 versus 2,130,599,640, a discrepancy of 303,528,186. Thus
even these individually integral star assignments, the pointwise b- and
degree-transport equations, and the full b-energy identity do not enforce
the signed-square identity on an arbitrary vertex mark. Face consistency,
component constraints, joint types of both diagonal pairs through each
face and additional marked-operator identities remain outside this
relaxation.

A concrete partial consistency check is the axis-major six-cube mask `9737c86897c837689737c868677c7cccabbabaaa011c1ccc`. It has face counts 9, 104, 0, 127, 0 at totals zero through four, a root link K3,3 on the two consecutive triples of coordinate axes, and the required cyclic detours beyond each root empty edge. Its other corners do not obey ordinary saturation. This witness tests the local equality case alone.
