# Eleven-point two-hole projection from six holes

This packet excludes a marked E94/H2 template on eleven points. Its holes have exactly one common vertex c, and it satisfies the tight-triple column equations below. It is the eleven-point restriction obtained by deleting two members of the tight triple in the thirteen-point six-hole case.

## Projection equations

Let W be the ten-point deletion of c. It has no holes. There is a bit z with E(W)=65-z. Each old vertex j has three binary entries M_ab(j), M_ac(j), M_bc(j). Each column has sum 5-z and their row sum is
s_j=degree_W(j)-18.
In particular every degree of W is between 18 and 21.

The two new holes in the restoration of c have disjoint old pairs. Let h_j indicate membership in one of their four old endpoints. The new ordinary link degree at j is
6+2*h_j-M_ac(j)-M_bc(j).

These equations are the hypotheses of this finite projection. The result does not assert a bound for unrestricted eleven-point templates with two intersecting holes.

## Complete ordinary and directed ancestry

On ten vertices, E64 and E65 with all degrees between 18 and 21 have minimum degree 18 or 19 by the degree average. A maximum nine-point ordinary deletion consequently has E45 or E46 at E64, and E46 or E47 at E65.

At nine points, maximum eight-point deletions have E at least 30, 31 and 32 respectively for E45, E46 and E47. The full eight-point hole-free cap is 34. The necessary eight-point ordinary rosters have 11346, 3037, 1017, 195 and four types at E30 through E34 respectively.

The higher three rosters and the complete 1241-type E47/H0 nine-point roster are included from tree 7d57bcceadc923cc58433c6cb705ba6907099ec2. The lower eight-point rosters were rebuilt from four vertices with the earlier pinned generator. For E30 one needs seven-point E19 through E23 maximum-deletion parents. For E31 one needs E20 through E23. The E19/H0 layer uses all six-point E11 through E14 hole-free parents and has 820 types. The E20/H0 layer has 364 types.

The main search enumerates every hole-free orientation, including empty and singleton rows. A disjoint incoming/outgoing choice determines every new fork. With zero new holes, the ordinary link is the complement of these fork pairs. It checks all completed tetrahedra and requires the new root to have minimum ordinary degree whenever it is selected as a maximum-deletion predecessor.

The E30 eight-point layer has 32329 directions and 159501214 row-search nodes. There are 140757 tetrahedron-free first extensions with the required E45/E46 edge size. The minimum-degree condition leaves five regular E45 directed labels, all of whose degrees are 15. None has a degree-compatible W extension.

The E31 layer has 10045 directions and 40277589 search nodes. It produces 25912 minimum-root first extensions. For W64, 2579 attachments pass the degree interval; for W65, 16 pass it. Every one fails tetrahedron-freeness.

The combined E32-E34 layer has 2585 directions and 11628938 search nodes. It produces 135811 minimum-root first extensions. Of 232499 W64 and 17615 W65 degree-compatible attachments, 1383 W64 and zero W65 attachments are tetrahedron-free.

The separate E47/H0 nine-point layer has 2669 directions. It produces 187 qualifying W65 attachments among 32009 degree-compatible choices. Together these layers give 1570 distinct labeled outgoing-row arrays. They cover every possible directed W under isomorphism and the maximum-deletion choices.

An exact directed isomorphism normalization gives 99 W64 and 29 W65 types. It refines colors by both incoming and outgoing neighbor colors and tests every permutation within any remaining equal-color block. All 128 canonical types and their rooted multiplicities are included.

## Restoring the common hole vertex

Fix a directed W. If I points into c and c points to O, the new forks are the old outgoing stars centred in I and the pairs inside O. There must be 14-z new forks, since 45 new pairs split into 29+z ordinary triples, two holes and the remaining forks.

Write f_j for the degree of j in the graph of forced new fork pairs. Its ordinary link degree is 9-f_j-h_j. Combining this with the projection equations gives
M_ab(j)=s_j+3-f_j-3*h_j.
For an unmarked vertex, f_j must equal s_j+2 or s_j+3. For a marked vertex it must equal s_j-1 or s_j. These intervals are disjoint, so the fork graph uniquely determines which four old vertices are marked. Their three unordered pairings are all tested.

Across the 1570 rooted directions the primary search finds 40 column-compatible attachments and 120 pairings. All contain an ordinary tetrahedron.

The independent checker starts from the unsimplified link equation, trying both values of h_j and M_ab(j) separately. It verifies that the remaining two binary columns can attain their required equal sums and constructs every candidate eleven-point graph directly from its rows and holes. It examines 5627064 fork-compatible incoming/outgoing choices and exactly the same 40 attachments and 120 pairings. Every candidate has 94 ordinary triples and an ordinary tetrahedron.

On the 128 canonical W types the same independent check examines 465544 fork-compatible choices, three column-compatible attachments and nine paired-hole graphs. All nine fail.

## Reproduction

Run node verify.js for both directed-W terminal checks and the canonical roster comparison. Run node verify.js --ancestry for the complete lower-order restoration and per-parent count replays. Run node rebuild.js to regenerate the E30 and E31 ordinary rosters from four points. The higher rosters were independently rebuilt in the signed-ten packet identified above.

The new exhaustive searches and the complete independent terminal computations ran in the JavaScript V8 code-mode runtime. A native Node shell replay and the full Lean formalization remain pending.
