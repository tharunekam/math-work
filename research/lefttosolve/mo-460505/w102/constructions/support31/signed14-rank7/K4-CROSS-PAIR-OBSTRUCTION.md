# Exact cross-pair missing-edge bound for every K4-generated host

Conditional continuation of FREE-HYPERPLANE-FRAME.md, ROOT-GRAPH.md and ROOT-HOST-MISSING-PAIR-BUDGET.md. This concerns the sole weighted rank-seven fourteen-residue orbit of the support-31 case, not unrestricted MO 460505. Work is independent of the constructive search reservations.

Let R be the fixed fourteen residues, Q the four shorts of a K4-generated host U, and t the number of positive-weight shorts in Q. The 182 nonresidue secant points of R have distinct labels (two points per residue pair). The 154 possible Q are exactly the cap quadrangles in the 70 four-coordinate sum-zero planes avoiding R and its secants. There are 126 Q with seven residue secant points in U, and 28 Q with nine.

Define a graph on the 56 cross pairs (q,r), q in Q and r in R. Join two cross pairs with different Q endpoints when their secants meet at a nonshort point. If both cross pairs were hosted, uniqueness of the host through that intersection would put them in one host. That host would contain two Q points, hence would be U, but U contains no R. Thus the missing cross pairs form a vertex cover of this graph. In particular, restricting the graph to any positive subset of Q forces a vertex cover made entirely of missing positive pairs.

The exact graph classification for every labeled Q is:
* Seven residue secants: sixteen disjoint edges (and isolates).
* Nine residue secants: six disjoint edges and six disjoint four-vertex paths (and isolates).

The resulting exact minimum vertex-cover sizes for a specified positive subset of Q are as follows. The two-point row records the multiset over the six choices; the three-point row is constant over all four choices.

| positive Q points | 7 residue secants | 9 residue secants |
|---:|---:|---:|
|0 or 1|0|0|
|2|2,2,2,2,4,4|4,4,4,4,4,4|
|3|8|9|
|4|16|18|

These missing cross pairs are distinct from the seven or nine forced missing residue pairs. Hence a wholly positive K4 host forces at least 23 or 27 missing positive pairs, respectively, without counting any other positive directions.

## Consequence for host counts

Use R_j for the number of hosts containing j residues. The established degree and pair counts give R_1=33-2R_0+R_3 and M_R=15-R_0-R_3. All four K4 shorts have frame score four or five, so none can be the fourth short of a three-residue host (FREE-HYPERPLANE-FRAME.md).

If all four Q shorts are positive, each has weight three and degree ten. The 36 non-U hosts through them are distinct, as two Q points already share U. Let y_j be the count of these hosts containing j residues; j is at most two. The number C of hosted Q-R cross pairs is y_1+2y_2=72-2y_0-y_1. Since y_0<=R_0-1 and y_1<=R_1, C>=41-R_3. But the vertex-cover bound gives C<=40 (seven secants) or C<=38 (nine). Consequently R_3>=1 or R_3>=3 respectively. Combining with the fixed missing residue pairs gives R_0+R_3<=8 or <=6. In the nine-secant case with all Q positive, necessarily 3<=R_3<=5 and 1<=R_0<=3. These restrictions prune host-incidence searches, and do not assume that the remaining weight-three directions have been found.

## Independent exact replays

Python enumerated residue secant labels in U and the opposite Q-pair secants, then used a binary vertex-cover recurrence. JavaScript independently enumerated all 70 coordinate planes and all 154 eligible quadrangles, computed the 56 cross secants and compared all pairs with different Q endpoints, then verified connected-component structure and exhaustively computed vertex covers on each component. All 181104 cross-pair comparisons and all 2464 positive-subset cover checks agreed. The only full-positive graph types were [7,16,16] (126) and [9,18,12] (28), where the entries are residue-secant count, minimum cover size and number of nontrivial connected components.

Local replay files: qmissing-all.py, qmissing-all.json, verify-cross-conflicts.mjs, cross-verify.stdout, graph14-4.json. SHA256 respectively 46df71f5f8d21f872b01e0cca68937516f1cd2b2fed2644a5032fe1d26903172, e8a0a640290d5e5ceb134290ef075014e0616577c1c2e66e2592ee79063529a3, e89d01f3a6f069af9ccc23a21a42acc4357edf9f0934da8d81352c35d2b96132, b65225d62983983c17905ae0ee394c9b237edb88457b10ed042a535a597fc123. The complete local archive pins both independently executed sources. No full histogram-rank pair, root proof, official Lean acceptance, upstream submission or merge is asserted.
