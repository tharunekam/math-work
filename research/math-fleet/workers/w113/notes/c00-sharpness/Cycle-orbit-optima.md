# Optimal half cost for the induced five-cycle rays

On the 13-vertex original Vega graph, give a cycle vertex capacity (26-16t)/130 and every other vertex 10t/130. The half has total weight 65/130. For 0 <= t <= 1, the minimum unordered edge weight is the corresponding piecewise quadratic below divided by 16900. The integer triples list its constant, linear and quadratic coefficients.

| Number of supports | Through first switch | Middle piece | Last piece |
| ---: | --- | --- | --- |
| 52 | (338, -416, 328) through 13/18 | | (0, 260, 40) from 13/18 |
| 4 | (338, -286, 248) throughout [0,1] | | |
| 10 | (338, -676, 588) through 13/28 | (0, 390, -140) from 13/28 to 13/18 | (0, 260, 40) from 13/18 |

## Exact independent certificate

The original adjacency on vertices 0 to 12 has 28 unordered edges and 8 automorphisms. Of the 1,287 five-subsets, exactly 66 induce a cycle. The verifier derives the automorphisms by degree- and adjacency-preserving backtracking and checks that the twelve supplied representatives partition the 66 supports.

For a support H, a full set F, and a pivot z outside F, put h=|F intersect H| and l=|F outside H|. In integer capacity units the pivot amount is R=65-26h+(16h-10l)t. Its nonnegativity and its upper capacity give a closed rational interval, possibly empty. Write C=26-16t and U=10t. Let nCC, nCU and nUU count the original unordered edges of F by the membership of their two endpoints in H. Let gC and gU count the pivot's selected neighbors in and outside H. The exact unordered cost numerator is

    nCC*C*C + nCU*C*U + nUU*U*U + R*(gC*C + gU*U).

The program expands this expression directly as an integer polynomial. It visits 53,248 distinct (F,z) records per representative. The twelve runs produced 638,976 records, 293,496 nonempty feasible domains, and 526,826 closed intersections with the proposed optimal pieces. All 1,580,478 cleared quadratic Bernstein controls were nonnegative. No intersection required the implemented interior stationary-point fallback. Every piece has one fixed full set and pivot that attains its polynomial on the entire closed piece. Costs match exactly at both switches. The 66-support coverage represents 3,514,368 policies and 2,912,688 overlaps by symmetry.

The reduction from arbitrary fractional halves to a full set plus at most one pivot uses the original graph being loopless and its edge coefficients being nonnegative. Moving mass between two fractional coordinates with their sum held fixed gives a concave quadratic, so one endpoint of that move has no greater cost. Iterating removes a fractional coordinate at every step. This gives the finite optimizer without a discretization of capacities or t. This certificate concerns the graph and the declared rays. Additional OMA branch-admission hypotheses have their own proofs.

| Representative H | Orbit size | Attaining F bit mask / pivot (piece order) | Policy-record SHA-256 prefix |
| ---: | ---: | --- | --- |
| 242 | 4 | 5767/5, 4743/10 | `931f61cec2ee` |
| 481 | 8 | 3667/7, 2643/10 | `1a989d562701` |
| 482 | 4 | 5767/5, 4743/10 | `0f9efd8951c4` |
| 1264 | 4 | 3395/4 | `5868d421d4b5` |
| 2226 | 8 | 5767/5, 4743/10 | `438114e08015` |
| 2465 | 8 | 3420/0, 3356/6 | `c948c9fa3f70` |
| 2466 | 8 | 3420/1, 3356/6 | `bea683b4ad42` |
| 2849 | 4 | 3420/0, 3356/6 | `6eff8efb36e7` |
| 3248 | 8 | 3407/4, 3399/3, 3143/8 | `dfd0c5897a03` |
| 6433 | 4 | 3420/0, 3356/6 | `5a5d4322f4d9` |
| 6434 | 4 | 3420/1, 3356/6 | `eb1cd7252bc4` |
| 7312 | 2 | 3407/4, 3399/3, 3143/8 | `018c7074fded` |

Run `node verify-orbit-bernstein.mjs` to regenerate `orbit-bernstein.json`. It includes all complete hashes, the eight-automorphism partition, cleared-control statistics and the exact domain covered by every attaining policy. Records are hashed in increasing full-mask, then pivot order with the same serialization as the original support-481 run. That digest independently reproduces `1a989d562701265f31e485a962c1c01c69b0a7cb251043676366b5eae0195422`.

Verifier SHA-256: `6b6d6b958ae7d72e0750413b39f26ce7cd9d1e324b2643a24c3f08eb576ff9c8`. JSON SHA-256: `1e71160e32e2abe156f6bef6f4528bec8d2b9f9fa9eeaa956ca7d2f144f312ab`.
