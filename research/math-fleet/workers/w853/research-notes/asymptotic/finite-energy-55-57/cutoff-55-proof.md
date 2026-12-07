# Natural path-distance permanent at order 55

For order 55 let Dᵢⱼ=|i−j| and Aᵢⱼ=f(|i−j|), where f(0)=0 and f permutes the positive distances. Every nonidentity f satisfies per(A)>per(D). The verified upper endpoint for the normalized natural permanent is 1.193057645241.

Set δ_d=f(d)−d, L=Σδ_d², and q=L/55². The integer L is even since Σδ_d=0. The cofactor calculation proves every positive even L through 54, and the fine local comparison proves L=56. Of the remaining energies through 88, the combination of local and direct estimates settles 72, 78, 80, 82, 84, 86 and 88 without inspecting individual permutations. The nine exceptional energies are listed below. The previously archived full-pair reflected proof covers every even L≥90.

| L | Explicit permutations requiring a block comparison |
| --- | --- |
| 58 | 27 |
| 60 | 428 |
| 62 | 1,563 |
| 64 | 5,071 |
| 66 | 3,682 |
| 68 | 776 |
| 70 | 67 |
| 74 | 378 |
| 76 | 15 |
| Total | 12,007 |

At each exceptional energy the local comparison partitions the stochastic variance. Any local failure forces an explicit lower bound on raw variance R=‖H(A−D)H‖²_F/q and an upper bound g on a rounded local slope G=2Σb_dδ_d/L. The direct expansion covers a union of closed intervals for R. When both estimates leave an interval [l,h], the raw variance and local slope belong to the same permutation.

For either direct assignment profile a_d, consider the simultaneous upper bound M on −16Σa_dδ_d−2sΣb_dδ_d+tΣw_dδ_d² over all permutations of exact energy L. The integer s is nonnegative. For t≥0 use outward upper raw coefficients w_d and endpoint r=l; for t<0 use outward lower raw coefficients and endpoint r=h. Then (L(tr−sg)−M)/(8L) is a lower bound on the direct slope 2Σa_dδ_d/L. Setting a=0 can also certify that the proposed cell is empty. The profiles and all costs in this calculation have common integer units.

To extract the remaining permutations, let C,J denote a permutation's rounded capacity and joint slopes. On the given local and raw interval let c,j be their certified floors. If substituting an integer C* and j in the direct lower bound gives a strict result, failure requires C≤C*. Similarly a successful test at c,J* implies J≤J*. Each accepted threshold is checked by exact arithmetic. When a threshold gives no improvement the program uses the unconditional sum of the rowwise maximum possible scores. For energies 58 and 60 the earlier two-score enumeration already suffices.

The exact-energy assignment graph now tests five necessary conditions at once. Write u_d and v_d for lower and upper raw coefficients. Its additive score vector is (Σv_dδ_d², −Σu_dδ_d², −2Σb_dδ_d, −2Σa_dδ_d, −2Σa′_dδ_d). Every unresolved permutation on this cell must dominate (l,−h,−g,−C*,−J*)L componentwise. At every graph vertex the verifier computes maximal remaining values of the five scores and of nonnegative linear combinations. A prefix can be discarded as soon as a recorded upper value falls short of its corresponding threshold on every remaining cell. All edge, suffix and prefix scores are exact integers. The graph uses the displacement bound |δ_d|(|δ_d|+1)≤L and the sorted minimum completion energy proved in exact-energy-path.md.

Every one of the 12,007 explicit survivors passes a four-column-block supporting plane from the existing W853 variational proof. The programs compare integer numerators against L/(256·55²); equality would fail. This proves the original inequality with the same quantitative margin convention as the adjoining cutoff certificates. Different valid reference planes can cover the same set of permutations. For example, at L=70 the stand-alone check covered 67 rows with 15 references, at L=74 it covered 378 rows with 29 references, and at L=76 it covered 15 rows with 6 references.

Run `node finite-energy-55-57/cutoff-55.js` from research-notes/asymptotic on the W853 tree containing the 55 upper-range and 56/57 packets. It creates a fresh temporary directory, rebuilds the order-specific analytic inputs, and directly checks every displacement range. The first calculation also used an independent implementation of the integer block tangent. Its row and column quota checks are exact. An independent sweep on the rank-two representation j−i=(−i)·1+1·j recovered the full natural permanent and agreed with the W853 reference at 55, 56 and 57.

For the recorded first calculation, unpack order-55-first-data.tar.gz in this directory. The archive contains the complete scalar inputs, raw-variance subdivisions, exact-energy graph results, explicit permutations and all 253 reference-plane coverage lists. Run `python3 verify-55-range.py first-55-data` to reproduce cutoff-55-first.json. Run `node verify-55-first-planes.js first-55-data` to recompute every recorded integer block inequality with the existing W853 four-block implementation.
