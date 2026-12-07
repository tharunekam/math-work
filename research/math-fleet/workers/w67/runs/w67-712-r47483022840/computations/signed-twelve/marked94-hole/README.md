# A marked one-hole eleven-point exclusion

This packet excludes an admissible eleven-point template with 94 ordinary triples, a single hole, ordinary degree 27 at all three hole vertices, ordinary degree 26 at one further vertex, and ordinary degree 25 at the other seven vertices. The result is the marked endpoint used in the thirteen-point case 7208 reduction.

An admissible template has a tetrahedron-free ordinary 3-graph and a partial orientation with no opposite arcs. An ordinary triple contains no directed fork. A hole is a triple which is neither ordinary nor a directed fork.

## Prerequisite

The complete E48/H0-rooted E67/H0 exclusion in tree 417a14677e779c1d62deef60b2b6079b085060dd was published at commit 1754665e5d86d0113f9b04d9a46645092efa8602, under

`research/math-fleet/workers/w67/runs/w67-712-r47483022840/computations/signed-twelve/two-hole-exclusion/`

Together with the earlier nine-point E48/H0 cap, it implies that every E67/H0 ten-point template has ordinary degree sequence consisting of nine 20s and one 21. This implication follows because each nine-point deletion has at most 47 edges, while the ordinary degree sum is 201.

The same pinned source reconstructs the four E34/H0 and 195 E33/H0 eight-point ordinary types. Their ordinary maximum-deletion ancestors lie among the complete seven-point E21, E22 and E23 families. The ordinary seven-point cap 23 and eight-point hole-free cap 34 are recorded in the preceding two-hole packet.

## Marked reduction

Let the unique hole be {a,b,c}, and let x be the further vertex with degree 26. For a hole vertex i, deleting i leaves E67/H0. Consequently each pair codegree satisfies c_ij at most p_j-20. The sum of these caps is 55 and the actual pair sum is twice 27, giving exactly one unit of codegree deficit at each hole vertex.

The internal sum of deficits on the three hole pairs is an integer delta equal to zero or one. Relabel so the possible internal deficit is on ab. Then c_ab=7-delta and c_ac=c_bc=7. Deleting the hole leaves an eight-point hole-free graph K with
E(K)=94-81+(21-delta)=34-delta.
Restoring a first gives a nine-point E47/H0 graph, with degree 13+delta at a.

For an old vertex j, write epsilon_ij for its codegree deficit at a hole vertex i, and let m_ij(j) indicate that {i,j,hole-partner} is absent for the corresponding pair of hole vertices. More explicitly, m_ab(j)=1 exactly when {a,b,j} is nonordinary, and similarly for ac and bc. Their totals are 1+delta, 1 and 1 respectively.

The restored nine-point ordinary degree and link degree at j are
D9(j)=16-1[j=x]+epsilon_bj+epsilon_cj-m_bc(j)
and
t(j)=D9(j)-D8(j)=3+1[j=x]+m_ab(j)+m_ac(j)-epsilon_aj.

The nonnegative vector epsilon_bj+epsilon_cj has total 2-delta. The vector m_bc is a unit vector. If delta=1, epsilon_aj vanishes on all eight old vertices, and the remaining link correction is the sum of a two-element indicator and a unit vector. If delta=0, it is the sum of two unit vectors minus one unit vector.

These conditions are necessary for every marked endpoint. The first implementation applies their entrywise and sum inequalities. The independent implementation enumerates the indicated unit-vector decompositions explicitly.

## Exact computation

Every hole-free orientation of every one of the 199 eight-point ordinary types is included, with empty and singleton rows retained. The dynamic-row implementation takes 7903709 search nodes and the independent fixed-row implementation takes 899393 nodes. Both find exactly 457 orientations.

For each orientation, disjoint incoming and outgoing sets describe every possible first restoration. Both implementations count 184746 choices with the required edge count and 7440 tetrahedron-free E47/H0 children. The marked degree conditions leave the same single directed child in both runs. Its ordinary degrees are
16,16,16,16,17,17,15,15,13.
The possible marked vertex x is old vertex 6 or 7.

The terminal checker tries all 19683 incoming/outgoing choices for restoring b to this nine-point child. Exactly 1522 choices have the required sixteen new forks. It constructs the entire ten-point ordinary graph directly from every such orientation. None has the required degree sequence with a unique 21 at marked vertex 6 or 7 and degree 20 everywhere else.

The marked E94/H1 endpoint is therefore excluded.

## Reproduction

Run `node verify.js` to repeat both full first-stage searches and the direct terminal search. Run `node verify.js --rebuild` to additionally regenerate the complete ordinary input roster from four vertices.

Both first-stage implementations and the direct terminal checker completed in the JavaScript V8 code-mode runtime. Exact outputs and source objects are included. Native Node shell replay is pending executor recovery. Lean formalization of this computational reduction remains pending.

An earlier exploratory all-in-one execution was interrupted by a code-mode runtime replacement. Every result used in this packet was rerun after that replacement, with immutable source and output checkpoints.
