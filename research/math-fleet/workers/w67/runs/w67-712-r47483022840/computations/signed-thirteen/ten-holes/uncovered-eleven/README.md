# Minimum holes at E99 with an uncovered ordinary pair

Every ordinary tetrahedron-free eleven-point family with 99 ordinary edges and some uncovered ordinary pair needs at least nine holes in every admissible orientation. All 26 such ordinary isomorphism types have a nine-hole orientation. The 26 types have a total of 2,898 distinct labelled direction assignments in their chosen canonical coordinates at equality.

In the thirteen-point W67 H10 profile, deleting the regular light/heavy vertices supplies E99/H6 while retaining both exceptional vertices and their uncovered ordinary pair. The inequality H≥9 excludes that restriction directly.

## Complete ordinary ancestry

The unrestricted M(n) maxima on 4–10 vertices are 3,7,14,23,36,54,75. Only the final upper bound 75 is used here beyond the from-four reconstruction in this source. Its unconditional census is in Git tree `47e1147f42392a1e5e1cbb9e5e9c9a50bcd3d7bc`. The preceding paired-deletion proof in `1d0e149492fe6fe1f41b473f65a23620db4e583a` gives the maxima with a distinguished uncovered pair Z7≤21, Z8≤34, Z9≤51 and Z10≤72. Its entire small marked reconstruction is rerun here.

At E33 on eight, a maximum deletion has at least ceil(5·33/8)=21 edges. If deleting a marked endpoint, restore it to the full ordinary seven-point rosters E21/22/23, containing 1,016/86/4 classes. If deleting outside the marked pair, restore any uncovered-pair E21–23 predecessor while preserving the pair. The union has 97 E33 isomorphism types with an uncovered pair. At E50 on nine some nonendpoint deletion has at least 33 edges since 7·32+2·36=296<300. At E72 on ten some nonendpoint deletion has at least 50 edges since 8·49+2·54=500<504. At E99 on eleven some nonendpoint deletion has at least 72 edges since 9·71+2·75=789<792. The distinguished-pair bounds account for every upper layer.

| Child | Compulsory nonendpoint parent range | Uncovered-pair flags | Valid labelled lifts | Distinct types |
| --- | --- | ---: | ---: | ---: |
| E50 on 9 | E33 or E34 | 100 | 922 | 129 |
| E72 on 10 | E50 or E51 | 132 | 228 | 36 |
| E99 on 11 | E72 | 36 | 132 | 26 |

A direction consists of an outgoing subset for each vertex. Each outgoing subset must be independent in its ordinary link. The entire choice must avoid opposing arcs. Conversely any such choice forces a fork for every triple where a vertex points to both other vertices. The fork count is the sum of C(outdegree,2); all other nonordinary triples are holes. One solver branches on opposing arcs in optimistic maximum-row choices; the other removes unsupported whole-row choices under directional propagation and branches on a complete row. Both include singleton rows, run separately at each exact hole count 0 to 9, and compare all labelled row sets independently for each ordinary parent. Their exact-H6 runs take 3,482 and 1,560 nodes, with zero assignments. Their exact-H9 runs take 40,898 and 31,267 nodes respectively. The receipt includes the full ordinary parents, per-parent orientation counts, and an explicit sharp nine-hole witness.

Run `node coverage-eleven.js` to rebuild the census from four vertices, replay both direction algorithms, and emit the full JSON receipt. This is a research-level finite census; the relation to the thirteen-point mark uses the previously established signed-degree incidence profile.
