# Equality at independent mass two fifths on the 16-vertex Vega graph

For a nonnegative normalized weighting w, write alpha(w) for its maximum independent mass and b(w) for the minimum ordered edge quadratic form of a bounded half. On this literal graph, at alpha(w)=2/5 one has b(w)=1/25 if and only if the positive support induces a complete blowup of C5 with each of its five classes of total mass 1/5. The classification below combines exact external computation and mathematical arguments. It has not been checked by Lean.

## Finite separation

Fix a maximal independent set I of mass 2/5. Outside I, retain vertices of I-neighbor mass at most 1/5 in R0. At equality an independent J in R0 of mass at least 1/10 must exist. The strict alternative for the smaller maximum independent mass of R0 follows from the two-mixture Razborov argument and the light-endpoint bound on graphs on at most sixteen vertices, documented in 34b0e2a85bfdd2f7630442b1f7c756e1c92510e5 and afe7819eaa48f062001c338a03f7ea2e13055837. For each eligible J, all of its positive vertices must have I-neighbor mass exactly 1/5, since otherwise proportional filling of the missing 1/10 gives ordered energy strictly below 1/25.

The finite query tests these necessary linear implications for every maximizing I on the exact 16-vertex graph. It excludes supports contained in the 103 masks called MAX_BLOW in the source. The replay independently constructs and verifies a graph homomorphism from each of these 103 supports to C5. Excluding this list need not remove every C5-homomorphic support for the argument. The solver blocks supports together with their four checked graph automorphisms. The complete query terminated UNSAT after finding 123 surviving orbits. By size, 31 had nine positive coordinates, 57 had ten, 30 had eleven, and five had twelve. No other sizes remained. This query does not assume the outer-shore balance or core mass bound.

For each representative, augment its induced graph by any subset of the originally addable edges and retain every triangle-free augmentation. Adding edges can only increase b. Whenever a maximizing original I stays independent, alpha in the augmentation is still 2/5. Razborov's 2/5 bound and the preceding strict criteria therefore apply to it under the equality assumption. The resulting linear tests left 44, 67, 30, and five possible maximum-set cases across the four respective sizes.

Every one of these 146 cases has an explicit surjective graph homomorphism onto the same nine-vertex core, pulling its four-cell independent set back to the specified I. The exact replay checks every edge, surjectivity, and the entire preimage. Give each image vertex the total weight of its preimage. Every core weight is then positive. Its maximum independent mass is 2/5 since an independent set pulls back and the four cells have mass 2/5. Pulling halves back proportionally shows original b is at most core b. Consequently equality would hold on the core as well.

In the core the four independent cells form a 2 by 2 grid. The hub sees all cells and two pairs of endpoints see the respective rows and columns. The only edges among the five non-cell vertices form a matching on those pairs. At equality the R0 constraints on the four independent cells force every row and column sum to equal 1/5. For example, a row below 1/5 is the unique cheap row and its positive endpoint can be added to any eligible fill omitting it. This contradicts the strict-price condition. The nine-core argument in cec1b84837e1b7f10efd4fbe66d12f8585099244 supplies a strict sparse half for every such positive weighting, by an elementary two-half bound for a small endpoint pair and two finite rational interval certificates on the complement. All 123 surviving support orbits are thereby excluded from true equality. Every genuine equality support is therefore C5-homomorphic.

## Characterization of the C5-homomorphic case

For any homomorphism into C5, the sum of the masses in each pair of nonadjacent target classes is at most 2/5. The five such sums total 2, so all five bounds are equalities. Solving the cyclic equations gives mass 1/5 in each class.

Suppose a positive edge is missing between consecutive classes U and V in the sense that some u in U and v in V are nonadjacent. Fill all of U and all of the unique class nonadjacent to both U and V, and take half of each vertex weight in V. This is a half. The complete blowup's ordered energy on it is 1/25. The missing edge removes a positive contribution, so the actual energy is strictly less. Hence equality forces all allowed adjacent-class edges to be present on the positive support.

Conversely in a complete balanced blowup, edge energy depends only on the five allocated class masses, each at most 1/5. Weighted rounding to a mask and pivot gives a minimum with two full classes and one class at 1/10. If the full classes are adjacent their edge already gives more than 1/25. Otherwise the pivot is adjacent to at least one full class, giving at least 1/25. Choosing a pivot adjacent to exactly one realizes 1/25. Exhausting all 65,536 induced supports gives 1,311 complete blowups. By sizes five through nine the counts are 158, 474, 476, 183, and 20.

## Transfer to a neighborhood

The earlier Lipschitz argument gives continuity of b on the weight simplex, and alpha is the maximum of finitely many linear forms. Suppose counterexamples with alpha tending to 2/5 from below existed. A convergent subsequence has limiting alpha=2/5 and b at least 1/25. Razborov's bound gives equality there. Its positive support is C5-homomorphic by this classification. Along the subsequence the mass outside that single fixed support tends to zero. Once it is at most 1/300, the independently archived C5 deletion theorem gives b at most 1/25, contradicting the counterexamples. This proves a qualitative open alpha-neighborhood, subject to the stated external inputs. The broad remainder of the target's strict alpha range remains open.

## Reproduction

Save these five sources together and run python3 -B equality_boundary.py with system libz3.so.4 and a C++17 compiler.

- equality_boundary.py at 3432a516903bd2e4bea2ba60543033a8dadbaf63
- equality_face.py at a5969a0637c8120fac4c6f870c2fdcb386ccf2a1
- equality_augment.py at 8f9b549fafaced6d1952e102d27e539f0c9fa1ca
- support_core_maps.py at 6aaf7f5308f8cf5262939f817c70443bff947684
- contracted_cover.cpp at 3e3f23c67859e24d5fbfc808669a75854b7a951f

The completed fresh replay JSON at 9e2cf6686ae738fad348ba5215cc56dc61a888e0 contains the actual 103 C5 colorings, 123 orbit representatives, 146 maximum-preserving maps, two interval receipts and all support counts. The checker identified no unknown solver answers. The interval checks evaluate fixed half-vector witnesses valid on full boxes of real weights. They do not discretize the weights. The Lean target still contains its original proof gap.
