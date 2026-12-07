# A mixed 88-plane cone in a complete ordinary STS(133)

Eight explicitly given root-block orbits with at most one point per layer in just one of the eight orbits lead to 88 actual rooted STS(13) planes. The other seven root-block orbits use repeated direction layers. The file `mixed-88-planes.json` supplies the eight ray blocks and all 266 physical base triples.

The exhaustive physical hull distribution is 2,926 triples generating order 3, 22,880 generating order 13 and 357,500 generating all 133 points. All 88 thirteen-point subsystems are the prescribed rooted planes. Each of the twelve nontrivial physical orbits is a cap. Run `node verify.mjs ./mixed-88-planes.json` to replay pair coverage, equivariance and every triple hull.

There is an independent obstruction to extending the underlying 88 fixed rooted planes to a solution. On the 66 rays of the root, delete the 15 pairs covered by each of the 88 blocks. An additional six-ray block must be a six-clique in the resulting graph. There are exactly 33 such six-cliques. Forty-seven of the 75 remaining ray-pair orbits are absent from every one of them. In particular some physical ray pairs cannot be covered by any additional plane through the root, even if the overlying geometry is allowed to have trivial automorphism group. Moreover, none of the six-cliques can be developed into an internally pair-disjoint orbit of eleven six-cliques. `verify-mixed-rays.mjs` checks both assertions directly from the eight original ray blocks.

The ray-pair test and the complete ordinary table use the same root blocks. This verifies a positive simultaneous gluing while pinpointing the uncovered incidence preventing a full solution.
