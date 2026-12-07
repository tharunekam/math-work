# All 89 factorization inputs with a group order divisible by three and greater than six

The [literal atlas](high-symmetry.json) records one K14 factorization and one order-three generator for each of the 89 isomorphism classes whose full automorphism group order is divisible by three and greater than six. The condition refers to the fourteen-point factorization alone. The marked subsystem or exterior incidence may retain a smaller group.

| Full group order | Isomorphism classes |
|---:|---:|
| 12 | 76 |
| 21 | 1 |
| 24 | 3 |
| 39 | 3 |
| 42 | 2 |
| 48 | 1 |
| 84 | 1 |
| 156 | 1 |
| 192 | 1 |

The class counts in this table are due to Kaski and Östergård. Their Table 3 independently checks completeness of the reconstruction. Its list of group orders also shows that a Sylow three-subgroup always has order three, so all choices of an order-three subgroup on a given factorization are conjugate. [Published full classification](https://arxiv.org/pdf/0801.0202).

The [tetrahedral calculation](tetrahedral.md) recovers the 24, 48 and 192 rows and the [odd-prime reconstructions](README.md) cover the seven- and thirteen-symmetric rows. It remains to recover the 76 group-order-twelve cases. Any such group with a nonnormal Sylow three-subgroup has four such subgroups. Its conjugation action is transitive on these four objects and faithful, since a kernel contained in a Sylow subgroup would then be contained in their trivial intersection. The group would therefore be the index-two alternating subgroup of the symmetric group on four letters. The complete tetrahedral calculation shows that no K14 factorization has full group order twelve while admitting this group. The remaining order-twelve groups have a normal subgroup of order three.

Normalize its generator g to multiplication by three modulo thirteen and the fixed matching as in the [general order-three classification](../order-three-factorizations/README.md). The normalizer preserving this matching has 96 effective elements after quotienting by g. A full group of order twelve with normal Sylow three-subgroup gives an order-four subgroup of these 96 elements. The [subgroup and matching-cover checker](high-symmetry.cjs) finds 171 order-four subgroups in 43 conjugacy classes. It acts each on the 17,280 previously derived g-orbits of physical matchings. An additional orbit is feasible precisely when its members have disjoint seven-edge-orbit supports; exact covers of all 28 edge orbits give all invariant factorizations. Only five of the 43 representative actions admit a cover, with 224, 256, 16, 240 and 144 covers respectively.

These give 880 distinct normalized covers across the chosen representatives. Canonicalizing by all 96 relabelings gives 80 types with distinguished g-subgroup. For each the complete vertex-automorphism search computes its full order, and verifies that all order-three actions are conjugate up to inversion. Exactly 76 have full order twelve. Four have larger groups of orders 48, 84, 156, and 192, already represented by the other constructions.

Run `node high-symmetry.cjs` to rebuild all 89 entries. The [physical pencil search](mixed-replay.cjs) accepts this atlas or any of the individual families. A factorization is an input to a marked 27-arc and does not itself supply a 66-point direction design.
