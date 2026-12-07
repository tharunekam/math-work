# Fourteen-point factorizations admitting the alternating group on four letters

Exactly five one-factorizations of the complete graph on fourteen vertices admit a faithful action of the alternating group A4. There are three isomorphism types with automorphism group of order 24, one with order 48 and one with order 192. All five are nonperfect. Each has a single conjugacy class of order-three subgroups. Thus these five explicit inputs suffice for testing a nontrivial stabilizer of the marked split arc in the presence of tetrahedral symmetry on its fourteen-point factorization. The extra involutions need not preserve the physical 13-section or exterior pencils.

An order-three automorphism of a one-factorization fixes at least one of its thirteen factors. Any invariant matching pairs fixed vertices among themselves. The fixed vertex count is even and congruent to fourteen modulo three, so a nonidentity element fixes two or eight vertices. With eight fixed vertices, all twenty-eight pairs among them would require seven invariant matchings. On the remaining two three-cycles, an invariant matching must pair the two cycles using one of only three relative phases. Thus eight fixed vertices are impossible.

A transitive action of A4 has degree 1, 3, 4, 6 or 12. The corresponding point stabilizers are A4, the normal Klein group, an order-three subgroup, an order-two subgroup and the trivial group. These subgroup types are each unique up to conjugacy. On the five transitive actions an order-three element fixes respectively 1, 0, 1, 0, 0 vertices. An action on fourteen vertices with two such fixed points therefore has one of the seven faithful decompositions below. The omitted decomposition 1+1+3+3+3+3 has the normal Klein group in its kernel.

| Vertex orbit sizes | Individually admissible matching orbits | Distinct edge-orbit supports | Invariant factorizations |
|---|---:|---:|---:|
| 1+1+12 | 3 | 3 | 0 |
| 1+1+6+6 | 35 | 11 | 64 |
| 1+1+3+3+6 | 3 | 3 | 0 |
| 1+4+3+6 | 6 | 1 | 0 |
| 1+4+3+3+3 | 594 | 147 | 0 |
| 4+4+6 | 23 | 6 | 0 |
| 4+4+3+3 | 69 | 13 | 0 |

The [enumerator](tetrahedral.cjs) constructs all even permutations of four letters. The three-point action is on the three perfect matchings of four vertices, the four-point action is natural, the six-point action is on their edges, and the twelve-point action is regular. For each candidate vertex action it generates all 135,135 perfect matchings of fourteen vertices. A matching orbit may occur in a factorization exactly when its translated matchings have pairwise disjoint edge sets. Their union is an invariant set of physical edges. An invariant factorization is an exact cover of the complete edge set by such admissible orbits.

Only the action 1+1+6+6 yields any covers. The 64 literal edge factorizations fall into five uncolored isomorphism classes with multiplicities 16, 16, 8, 16 and 8. The search enumerates all vertex isomorphisms without fixing an A4 action, and enumerates all automorphisms of each representative before counting its order-three subgroup conjugacy classes. [Representatives, action counts and explicit generators](tetrahedral.json).

These group-order counts agree with Table 3 of Kaski and Östergård’s complete classification of K14 one-factorizations. Their construction supplies the prior full catalogue. The seven-action reconstruction here selects the concrete inputs for the exterior incidence problem. The subgroup-marked perfect catalogue has no isomorphic member among the five. [Kaski and Östergård](https://arxiv.org/pdf/0801.0202) · [Perfect-input enumeration and physical extension theorem](../order-three-factorizations/perfect-extensions.md).

```sh
node tetrahedral.cjs > /tmp/tetrahedral.json
cmp tetrahedral.json /tmp/tetrahedral.json
```
