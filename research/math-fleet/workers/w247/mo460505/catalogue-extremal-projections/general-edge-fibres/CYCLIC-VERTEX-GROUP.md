# A physical edge-fibre quotient has cyclic vertex symmetry of order at most four

Under the Klein action and six-noncollinear-fixed-directions hypotheses of the [order-five theorem](NO-PROJECTED-FIVE.md), the symmetry group of the unlabelled vertex support family is cyclic and its order is 1, 2 or 4. This sharpens the 2-group restriction without any further assumptions on how the symmetry lifts.

The symmetric group on six vertices has a Sylow 2-subgroup of order sixteen. A square on four vertices, together with the independent transposition of the other two, gives an explicit copy. Every 2-subgroup is conjugate to a subgroup of this copy. The verifier starts at the identity subgroup, adjoins every element of the Sylow subgroup and repeats for all newly encountered subgroups. Conjugacy is tested with all 720 vertex permutations.

Up to conjugacy this gives seven subgroups of order four, seven of order eight and one of order sixteen. For each group, the [necessary section parity test](README.md) runs on every invariant choice of the two complementary five-sets at each vertex. Five Klein four subgroups and all eight groups of larger order have zero surviving vertex choices. The two cyclic order-four subgroups do have surviving choices. A 4-cycle on four vertices leaves twelve of 2,016 choices, and a 4-cycle accompanied by a disjoint transposition leaves eight of 756. The remaining groups of size one or two are cyclic. This establishes the claim. A surviving vertex choice satisfies only this necessary projection test.

Run `node sylow-two.mjs` in this directory. The [complete class table](sylow-two-receipt.json) gives generators in image-list notation, all orbitwise choice counts, and the successful parity counts for every class.
