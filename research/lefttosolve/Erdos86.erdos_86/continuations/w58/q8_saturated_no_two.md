# Ordinary saturation excludes empty squares through dimension eight

**Statement.** Let H be a spanning cube subgraph, and suppose every geometric
square contains 0, 1 or 3 edges of H. Suppose every missing cube edge has a
three-edge detour in H (equivalently, adjoining any missing edge creates a
square). Then H has no empty square if n ≤ 8. The case n ≤ 7 is already proved
in the signed-degree note. We give the additional n = 8 argument here.

Only the small final cycle and matching classifications below are computer
assisted. They involve Q4 vertex subsets, not graphs on Q8. The accompanying
JavaScript replay verifies them directly; there is no assertion of completed
Lean verification of this argument.

## 1. Saturation makes the empty directions at each corner interact

Write A for the signed cube adjacency (+1 retained, −1 omitted); t=A1=2d−n.
Let B connect both pairs of opposite corners of each empty square, b=B1,
and S={x:b(x)>0}. The previous signed-square identities give A²=nI+2B
and AB=BA. The two-rung fact used below has a direct local proof. Above
an empty square, three retained rungs force exactly two opposite-facet
edges: each adjacent pair of retained rungs forces its connecting edge
present, while a pair with just one retained rung forces the connecting
edge absent. Four retained rungs force all four opposite-facet edges.
Both outcomes violate the allowed face totals. Thus each transverse
direction has at most two retained rungs, and the sum of t over the four
corners of an empty square is at most −8.

At a vertex x, form its empty link: the vertices are directions appearing
in an empty square at x, and a pair is an edge when that square is empty.
Each link edge ij has four empty boundary edges in its square. A detour for
the opposite i-edge must use a transverse direction k. The two required
rungs already exhaust the two-rung budget, so neither of the rungs on the
other i-edge is retained. In the three-edge detour the translated opposite
i-edge is retained. In the translated square the two side edges are absent:
each corresponding side face has its base edge absent and exactly one rung,
so its top edge must be absent. The remaining translated i-edge must also
be absent (otherwise this translated square has exactly two edges).
Consequently the near i-edge is also on an empty ik-square. This proves
minimum link degree at least two, with the same proof for every boundary
edge and both of its ends. In particular b≥3 on S and in Q8 we have d≤5.

At every x∈S, saturation implies d≥2: degree zero prevents detours; degree
one would force the two missing sides of an empty square to use the same
retained direction and produce at least three rungs. Moreover if d=2, mark
each missing direction j by the nonempty set of retained directions that
detour the missing j-edge at x. Adjacent vertices in the empty link have
disjoint marks, again by the three-rung contradiction. Thus each used link
vertex has a singleton mark and the link is bipartite. Its minimum link
degree yields b≥4. In Q8 this proves
t∈{−4,−2,0,2}, and the following integer inequality on S:
t² ≤ 12b−32.

## 2. Exact moment rigidity

Assume S is nonempty and put N=|S| and q=N⁻¹Σ_S b. Thus q≥3.
On S, |t|≤4, and therefore |Ab|=|Bt|≤4b entrywise. As in the
localized Perron bound in the preceding signed-degree note, apply (I+B)^k
to this inequality, commute A past B, and normalize (I+B)^k b. Its limit
is a nonzero vector in the top Perron eigenspace of B: b is positive on
every nontrivial component, and adding I makes every non-Perron spectral
modulus strictly smaller. The identity A²=8I+2B now gives 8+2ρ(B)≤16.
Hence ρ(B)≤4 and q≤4 by the Rayleigh quotient of 1_S.

For the directed edges (u,v) of B|S, Hölder's inequality with three
exponents equal to three gives
\[
 (Nq)^3
 =\left(\sum_{uv}(b_ub_v)^{1/3}b_u^{-1/3}b_v^{-1/3}\right)^3
 \le \left(\sum_{uv}b_ub_v\right)
       \left(\sum_{uv}1/b_u\right)\left(\sum_{uv}1/b_v\right)
 = (b^{\mathsf T}Bb)N^2.
\]
Also Σb²≥Nq². Since B is symmetric nonnegative, its operator norm is
ρ(B); t outside S makes no contribution to Bt. Consequently
\[
 N(8q^2+2q^3)\le 8\|b\|^2+2b^{\mathsf T}Bb
 = \|Ab\|^2=\|Bt\|^2\le16\sum_{S}t^2\le16N(12q-32).
\]
The difference right minus left, divided by N, is
2(4−q)(q²+8q−64). The second factor is strictly negative on [3,4].
Thus q=4 and every intervening inequality is an equality. In particular
b=4 on S and t²=16 on S, so t=−4 and d=2 there.

All empty links on S are now C4: they are simple bipartite graphs with four
edges and minimum positive degree two. Each color is the unique detour axis
of both vertices in one of its two parts. At x each of its two retained
neighbors therefore has at least three retained edges (the shared edge and
the two lifted direction edges), so lies outside S. Since b=4·1_S and
Bt=−4b, commutation gives A1_S=−4·1_S. Thus exactly four host neighbors
of x∈S lie in S; they are exactly its four link directions and all four
edges are omitted in H.

Let C be one connected component of the host graph induced on S. Every
B-diagonal belongs to a square all of whose sides join vertices in that
component. Hence B1_C=4·1_C. Commuting with A shows B(A1_C)=4A1_C.
Outside S every B-row vanishes, hence A1_C=0 there. On S outside C there
is no host edge into C, and on C there are exactly four omitted ones.
We obtain the componentwise identity
\[
                   A1_C=-4\,1_C .
\]
In particular, **every external vertex has an even number of host neighbors
in C, exactly half of these edges retained**, irrespective of other
components of S.

## 3. Each component is a product of two genuine induced cycles

At any x∈C the four host directions split into two opposite pairs in its
C4 link. Each pair with one direction from each group bounds a unique
empty square. Start directed walks through x in the two groups, always
continuing along the unique opposite edge of the link. These walks are
periodic because “enter along a, exit along the opposite” is bijective on
the finite set of directed component edges.

The square-grid propagation can be made explicit. Along a horizontal
edge, the two vertical directions both persist at the next vertex, because
the two corresponding squares are empty. They form the opposite pair there:
they are the two link neighbors of the arriving horizontal direction.
Consequently each horizontal step and its translated copy across a vertical
step occupy opposite edges of an empty square; the continuation at either
end uses the same next horizontal direction because the two consecutive
horizontal edges are the two link neighbors of that vertical edge. By
induction a whole horizontal straight walk translates across one vertical
step with its axis word unchanged. Iterating across the original vertical
walk yields all grid sites, with both the horizontal and vertical axis
words unchanged. No global orientability assumption is required.

Thus these sites are x XOR p_i XOR q_j, where p_i,q_j are cumulative flips
of the two finite periodic words. Every horizontal axis occurs at a square
with every vertical axis, and perpendicular axes differ. Hence the two
global supports are disjoint. The image is the product of the two sets of
projected vertices. At every image site its four host neighbors inside C
are already supplied by the grid; connectedness gives the entire C. Each
projected induced graph has degree exactly two everywhere: the other
factor already supplies two of the four neighbors. It is connected, hence
a simple induced cycle. This remains true even if a straight walk initially
lists the same cycle multiple times.

An unused coordinate would yield an external vertex with exactly one host
neighbor in C (flip that bit at a point of C), impossible. For each factor
P⊂Q_h its indicator satisfies Adj(Q_h)1_P=0 over F2. Inside P this counts
its two cycle neighbors; outside P this follows by fixing the other factor
and invoking the even boundary of C. Since in characteristic two
Adj(Q_h)²=hI (two-step off-diagonal walks cancel in pairs), h must be even.
A two-coordinate factor is the full square; all its edges inside C are
omitted, so it creates a same-family empty square, contradicting the C4
link partition. The identical argument holds for the other factor. Both
have dimension at least four, and their dimensions sum to eight. Thus C is
P×Q with both factors even-boundary induced cycles in Q4 using all axes.

For later use the two retained directions at (p,q) are one from each
coordinate block. In fact, the common label detouring both P-link directions
persists along a P-link edge: the reverse endpoint has the identical set
of detour axes for that same missing edge. It is thus constant all along
the P-cycle at fixed q. Since every first-block axis appears on that cycle,
a fixed retained detour direction cannot use any of its axes. It belongs
to the other block. The other retained direction behaves symmetrically.
In particular each cycle vertex has exactly one retained boundary edge in
each factor fiber; its selection depends only on that factor coordinate.

## 4. The two four-dimensional cycle types are both impossible

The finite replay scans all 65,535 nonempty vertex subsets of Q4, retaining
exactly the connected induced two-regular ones with even boundary. There
are 72, all of size eight. Coordinate permutations and XOR translations
split them into an orbit of 48, represented by vertex mask 0x0776, and
an orbit of 24 represented by the cycle
P=(0,1,3,7,15,14,12,8), mask 0xd18b.

Every cycle of the 48-orbit has a square meeting the cycle at its two
opposite vertices (there are two such squares per cycle). At each of
these vertices the two fiber edges of that square are *both* available
outgoing directions: its other two fiber edges are the two internal cycle
edges, omitted in H. Exactly one outgoing direction is retained. Thus the
square has exactly two retained edges, impossible. Both factors must
therefore have the 24-orbit type.

In any fiber over p∈P the internal Q-cycle edges are omitted. Its
complement is another induced cycle Q'. Each Q' vertex has exactly two
neighbors in Q, and componentwise balance forces exactly one incident
retained edge from Q. The selected boundary edges are a perfect matching
between Q and Q'; by propagation this matching is independent of p.

For completeness the replay enumerates all four possible boundary perfect
matchings in the factor cube. On a square with one Q vertex, the selected
boundary-edge count is one, so its two internal Q' edges must have equal
states (allowed totals 0,1,3). The eight such squares connect all eight
Q' edge variables, forcing a common value e(p). For each of the four
matchings at least one square with two adjacent Q vertices has positive
selected boundary-edge count r; its remaining internal Q edge is absent,
and r+e(p) must belong to {0,1,3}. This uniquely fixes e(p) from the
matching (r=1 forces 0, r=2 forces 1), independently of p.

Every P-cycle edge above q∈Q is detoured through the unique selected
Q-direction at q. Its translated P-edge above the matched q'∈Q' is thus
retained. The matching is onto Q', so every P-cycle edge is retained over
every Q' vertex. A mixed square formed by a P-cycle edge and a Q'-cycle
edge has precisely 2+2e retained edges. Neither possible total is allowed.
This final contradiction proves that S is empty.

## Reproduction and scope

Run `node q8_saturated_factors.js` and compare stdout byte-for-byte with
the companion JSON. It reports all cycle orbits, the complete four matching
profiles, and auxiliary exact small-graph checks of the length-three-walk
bound. The proof only uses the cycle/matching classifications from that
finite computation. It imposes both ordinary saturation and the 0/1/3
face restriction; it does not prove the unrestricted cube conjecture, the
general signed positive-cone bound, or a higher-dimensional saturation
classification.
