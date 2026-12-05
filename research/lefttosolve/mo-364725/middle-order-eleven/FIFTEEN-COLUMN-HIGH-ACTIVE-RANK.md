# Fifteen nonapex four-simplices with active rank at least thirteen

For a finite integral-acyclic four-complex on any finite ground, fix an apex and perform genuine eligible nonapex free collapses. Suppose fifteen nonapex top facets F remain, and at least 28 eligible nonapex tetrahedron rows are occupied. Then the original apex chart contains a physical full-column unit, giving an acyclic extension on the same vertex set with complete three-skeleton. With the universal ≤10 active-rank criterion, only m−15 equal to eleven or twelve remain outside these two criteria for a fifteen-column residual. Here m is the number of occupied eligible rows.

The two-color bound in PROJECTED-SIGNED-SUPPORT.md puts the total weight of the full nonapex binary boundaries of a component union and its complement at most 75−2m≤19. Each nonempty union has nonzero boundary and costs at least five tetrahedra. All proper unions therefore sign by the ground-independent threshold fourteen; when there are at least two ordinary components this gives the unit. For a connected ordinary graph only its full odd boundary O needs a signing. Weight nineteen forces equality, all eligible rows double/triple and all ignored occupied rows singleton, so the relative trivalent theorem with forbidden apex star gives an actual unit. The only cases left are the unique unsigned tetrahedral types of weights fifteen and seventeen, both on seven vertices. Their arbitrary-ground exhaustiveness follows from MINIMAL-CYCLE-FACET-BOUND.md at c06c558e6eb192664465a113929c55bec59f1a17. Coning O at a fresh vertex gives a minimal binary four-cycle, which bounds the entire support of F on at most eleven vertices.

**A genuine exchange when an exterior vertex has degree five.** Its five top cells form x*boundary(T), with ten ordinary K5 internal ridges. Each omitted such row costs two in the budget slack, which is at most four in either case. Choose four eligible K5 tree edges. These rows belong to exactly their two cone tops in the genuine original, since they were eligible. The new top T is absent by binary independence and every face of its boundary already belongs to X. Replace a chosen cone top t₀ by T while retaining its proper faces. The coherent sum of all five cone boundaries is ±boundary(T) with coefficient ±1 on t₀. This operation preserves the integral boundary image, injectivity and acyclicity because the original top map and its replacement differ by an integer unimodular column operation. From the missing top t₀ use the four selected tree edges successively away from its root to remove the other four cone tops by genuine free collapses. The result is a true acyclic complex with eleven nonapex top cells. Its chart has a unit by the arbitrary-ground thirteen-column theorem (0a4c0aed668b4af6c217e1864347143d53e6f76b). The chart on its selected rows is exactly the remaining physical chart after the four K5 pivots in X: the surviving summed column is boundary(T), the other columns agree, and the four deleted internal rows were actual eligible pivots. Thus the same fixed-apex conclusion restores. This transfer applies with larger old counts whenever there is an available fixed-apex theorem after a four-column reduction.

After this reduction every exterior vertex has degree ≥8, by the small tetrahedral support gap. For support size at most nine, the pinned physical checker ExceptionalEvenFillings.cpp from the fourteen-column theorem enumerates all fifteen-five-set binary fillings and all eligible nonsingleton boards on m≥28 rows. There are at most thirty nonsingleton rows by (75−15)/2, so its complete double-deletion enumeration suffices. Give each of the two canonical input lines in THIRTEEN-COLUMN-APEX.md separately to the compiled program with arguments 15 28. The exact exit-zero native summaries were:

```text
weight 15: columns 15 lower_rows 28 leaves 31492 fillings 31492 dense 31442 boards 10853742 binary_rank_failure 5039772 unresolved_multicomponent 0 signed_tree_units 5813970 unresolved 0
weight 17: columns 15 lower_rows 28 leaves 27440 fillings 27440 dense 26960 boards 643616 binary_rank_failure 191054 unresolved_multicomponent 0 signed_tree_units 452562 unresolved 0
```

For support size ten or eleven, fix two of the exterior vertices w,z. R denotes the five-sets avoiding both. G denotes the four-sets whose z-cones occur but avoid w. Let H=O △ boundary(R), all boundaries over the binary field. The complete family F, disjointly by vertex type, is

    R, z*G, w*(H △ G), wz*boundary(G).

Indeed the tetrahedron rows not meeting w prescribe all the w-cofaces from R and z*G, since O avoids both w and z. Both exterior degrees are at least eight, so |R|+|G|≤7 and |G|≥2; the latter follows because a single four-set would give z-degree five. The shared link boundary(G) is nonzero, since otherwise z-degree is at most seven; it has size at least four. In particular |R|≤5. The total count condition is

    15 = |R| + |H| + 2|G minus H| + |boundary(G)|.

DoubleCone15.cpp at 94fc519aff28a4127862ad7c5184835374a6b6ca enumerates R on the n−2 remaining labels and G by its inside/outside counts relative to H. The R pruning uses the fact that one extra five-set can flip only five tetrahedron bits. It prints all fifteen-element fillings on the given support whose every exterior degree is ≥8. DoubleCone15Boards.cpp at e9b0b38d677d08a3435750e0467a8545909daf20 checks all their m≥28 physical restrictions, with the same literal signed rows and all deletions of at most two nonsingletons. This is an over-enumeration since a labeling can arise more than once. Compile both with g++ -std=c++20 -O3. For each weight pass its actual canonical masks without the multiplicity to DoubleCone15 with arguments n 7; feed its entire output to DoubleCone15Boards. All four input types completed.

```text
weight 17: done n 10 known 7 bases 0 small 0 splits 0 fillings 0
weight 17: done n 11 known 7 bases 0 small 0 splits 0 fillings 0
weight 15: done n 10 known 7 bases 11 small 11 splits 2865 fillings 210
weight 15: done n 11 known 7 bases 11 small 11 splits 8325 fillings 105
weight 15, n=10: rows 28 inputs 210 dense 210 boards 97860 failed_mod2 97860 multi 0 units 0 unresolved 0
weight 15, n=11: rows 28 inputs 105 dense 105 boards 48930 failed_mod2 48930 multi 0 units 0 unresolved 0
```

No larger-support candidate survives the binary rank required by an actual acyclic pair. The nine-ground boards with full rank all gave explicit physical units. This finishes the asserted high-active-rank range; the unrestricted original remains open.
