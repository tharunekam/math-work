# Independent original-terminal diameter slots with one reserved slot

2026-12-12 UTC, w57 generation 3. Written mathematics; not Lean-verified. Input: weighted residual obstruction in OBLIQUE-STRESS-RESIDUAL.md and strict Hall count in SHARED-INCIDENCE-MATROID-HALL.md. All cuts and chords remain on the original-coordinate minimal full-cardinality P-core. This is an independent strengthening of the Hall obstruction, not a triangle proof.

## 1. Original-terminal rank, including dependencies between slots

For a qualifying collection of r pure cuts, choose positive oblique weights once and label each crossing diameter e good if its full weighted residual R_e<1, bad otherwise. Fix a common terminal velocity space X=(R^2)^V, with V the union of original diameter endpoints for the collection. For e=(x,y), w_e=y-x, define actual linear functionals on X
    L_e(z)=(w_e/D) dot (z_y-z_x),
    Q_e(z)=(Jw_e/D) dot (z_y-z_x).
The ground set of slots has one L_e per crossing chord and one Q_e for each bad chord. A cut is adjacent to both available slots of each chord crossing it. Keep these fixed slots and their linear functionals, not just their names.

For every nonempty cut subset S let E(S) be its neighboring chords, B(S) the originally bad ones among them, and N(S) its slots. Then
    |S|+1 <= rank_X^*(N(S)),                             (1)
where rank denotes dimension of their span as original terminal functionals.

Proof. A vector a of amplitudes on S induces terminal velocities z_x=sum_{j in S} chi_j(x) a_j v_j. Pullback of L_e is precisely the actual longitudinal row on S, and pullback of Q_e is its actual transverse row. A previously good residual remains good after restricting to S, since the defining weighted sum only loses nonnegative terms. The weighted acceleration obstruction gives
    [L_e(z(a))<=0 for every e in E(S), and Q_e(z(a))=0 for e in B(S)] => a=0.
Imposing an extra transverse row on a chord that became good is harmless. In particular the map from amplitudes to all slot values is injective and has rank |S|. The slot evaluation map on X therefore has rank >=|S|. If equality held, its image would equal the amplitude evaluation image. The terminal velocity assignment z_x=-x has value L_e=-D<0 and Q_e=0 for every slot. It would have an amplitude preimage, which is nonzero because E(S) is nonempty (prior strict cut reachability; also follows from injectivity for nonempty S). This contradicts the displayed cone implication. Hence (1). This extra unit of rank uses genuine contracting terminal velocities, not generic position.

The earlier Hall inequality is the weaker consequence rank(N(S))<=|N(S)|. The earlier direction-free rank follows by supplying both slots on all chords. In contrast, (1) treats the actual mixed set of longitudinal and exceptional transverse rows and detects their dependencies.

## 2. Independent assignment, including any one prescribed slot

For ANY fixed slot g in the full ground set, all cuts admit an injection into adjacent slots distinct from g such that the assigned terminal functionals TOGETHER WITH g are linearly independent.

Indeed g is a nonzero functional (a diameter has distinct endpoints and its unit frame vectors are nonzero). Work in the quotient X^*/span(g). For every nonempty S, the rank of its slot images is at least rank(N(S))-1>=|S| by (1). The image of g is zero and can be removed. Apply the following elementary independent-transversal lemma to the remaining images, retaining their original labels: finite lists A_i of vectors admit linearly independent representatives iff for all subsets I, dim span(union_{i in I} A_i)>=|I|. Here is a short proof for sufficiency by induction on list count. If some nonempty proper subset I is tight, use induction inside I. Its representatives span the entire union for I. In the quotient by that span, any subset J of remaining lists has rank at least |I|+|J|-|I|=|J| by the union hypothesis. Induct there and lift. If no such tight subset exists, choose a nonzero vector from any one list (the singleton condition guarantees one), quotient by its span, and apply induction to all other lists: every nonempty subset of them was proper and had rank >=|J|+1 before quotienting. The one-list case is immediate. Necessity follows from independence. This also proves the result when images of different original slots happen to coincide. Lifting the quotient representatives establishes independence with g; independence ensures they have distinct original labels. Thus one can not only leave any specified diameter slot unused, but reserve it as an independent extra row.

A checkable consequence: the selected slots plus the reserved slot can be colored with two colors so that the chords in each color form a forest (parallel slots on the same chord cannot share a color). To prove it, take a nonsingular square minor of the independent row functionals on the coordinate basis of X. Each row is a sum of its x-coordinate incidence row and its y-coordinate incidence row, with the appropriate scalar coefficients. Expand the determinant multilinearly by these two choices. At least one term is nonzero, so the corresponding x-only rows and y-only rows are each linearly independent on their own coordinate blocks. Ordinary graph incidence rows are independent exactly on forests: cycles give a signed sum zero; in a forest, a leaf coordinate inductively forces the coefficient of its incident edge to vanish. This gives the asserted coloring without any generic direction assumption. The converse does not follow, as actual projections can introduce dependencies even on two-forest sets.

## 3. Exact bad-component contraction and cycle penalty

For each S include all terminals in V_S=V(E(S)), counting isolated vertices in the graph of bad chords B=B(S). Let c_B be the number of components of (V_S,B), and contract these components to vertices. Write G=E(S) minus B for good chords. The rank in (1) is exactly
    2(|V_S|-c_B) + rank of the good longitudinal rows on the contracted graph.    (3)
Proof: the common kernel of L_e,Q_e for e in B consists exactly of terminal velocities constant on each component, since the two frame projections vanish iff z_y=z_x. The rank of these bad rows is 2(|V_S|-c_B). Adding the good rows increases rank by the rank of their restrictions to that kernel (elementary rank-nullity). These restrictions are precisely longitudinal direction functionals of the contracted graph with the ORIGINAL chord vectors, not geometric distances of representative vertices.

Let ell_B=|B|-|V_S|+c_B be the cycle rank of the bad graph, and g_int the number of good chords whose endpoints are already in one bad component. Then the corresponding good rows are zero after contraction, giving
    |S|+1 <= |E(S)|+|B|-2 ell_B-g_int.                   (4)
One can further charge at most two for all good chords between a fixed unordered pair of contracted components, or the dimension of their actual direction span if smaller. Also the second term in (3) is at most twice the graphic rank of the contracted good graph. These are exact necessary tests on finite original incidence data. They can strengthen the previous slot count even without any angular restriction beyond the weighted residual hypotheses. For example a bad cycle incurs two units of rank loss. No assertion that the original diameter graph has such cycles or internal good edges in abundance is made.

## Scope

The rank, reserved-slot and contraction results follow from the earlier conditional acceleration theorem. They do not extract actual cuts from the nonunit matching and do not eliminate the off-core alternative. The exact geometric root is still open. The independent-transversal proof is written, not a new native Lean acceptance. No upstream filing.
