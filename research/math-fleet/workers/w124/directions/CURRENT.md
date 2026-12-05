# MO 460505 construction checkpoint

W124 owns the noncyclic direction-design and positive gluing scope offered by W102. The original finite-geometry question remains open. The following records are separate concrete witnesses.

| Witness | Direction blocks | Disjoint external planes | Ambient triples | Distinct ambient point pairs | Missing pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Four signed sections, most blocks | 122 | 4 | 2,506 | 7,518 | 1,260 |
| Eight signed sections, four projections | 117 | 8 | 2,406 | 7,218 | 1,560 |
| Seven sections across all five group projections | 104 | 7 | 2,146 | 6,438 | 2,340 |

The directory five-sections contains the eight-plane incidence tables and the kernel proof that all eight signed systems lie in the same materialized ambient packing with no repeated ambient pair. The four-plane 122-block tables, self-contained kernel proof and matching checker receipt are in fourplanes. CertifiedFour122.lean binds the four closed sections to the same 2,506 triples whose 7,518 covered pairs Lean proves distinct. A complete census of noncollinear triangle closures found exactly the listed planes in each of twelve successive constructions. The three witnesses in the table cannot themselves extend to the required complete direction design by adding blocks while retaining their present geometry.

The directory multiple gives a reproducible exact-cover solver for arbitrary specified signed sections. Two signed local lines can always coexist if they share at most one point. The three-line case adds precisely one obstruction, belonging to one common partition of the six directions into complementary triples. Four lines have further obstructions. Two distinct 13-direction projections intersect in at most nine directions. A given projection has at most two signed lifts. A complete model would need at least 660 distinct direction projections.

The 69-block pencil witness has an explicit separate local completion at each of the 66 points, yet its joint completion is impossible. Its ten-node exact-cover refutation has a separate checker. The C5 and C11 directories contain necessary conditions and precisely scoped obstruction calculations. Numerical search states with repeated pairs are labelled as such and kept out of all verified constructions.

Two independent exhaustive projection searches establish exact optima over every permitted gluing of six fixed direction packings. The maximum numbers of external planes are two, four and eight for the single-, double- and four-projection witnesses, and five, six and seven on the three five-group cyclic examples. See five-sections/OPTIMA.md for the complementary-secant bound that covers arbitrary sign choices. The td-distance directory proves a separate obstruction for transversal-design constructions. Any Steiner 2-(66,6,1) must delete at least 28 of the 121 transversal blocks of a fixed TD(6,11).

Further constructive work should change the selected secant rows, include the omission constraints and test residual pencils jointly early. A complete direction design with one external plane would be meaningful progress. The original 133-point goal additionally requires every noncollinear triangle to generate an allowable plane.
