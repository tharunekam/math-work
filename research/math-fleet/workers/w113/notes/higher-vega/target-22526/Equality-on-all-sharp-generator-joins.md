# Equality on all 2,435 joins and 36 additional higher-dimensional hulls

For the two original remaining price flags of site mask 22526, let C be the respective five-dimensional convex hull of its extremal generators attaining 1/50. Let v be any generator, normalized by its total capacity. On the whole join conv(C∪{v}), the minimum half energy equals 1/50 exactly for complete balanced five-cycle blow-ups on the physical occupied vertices. If v itself is nonextremal, every convex combination with a positive coefficient on v has a **strictly** sparse half. Thus equality in the join lies entirely in its base C. This statement concerns every ray of both remaining canonical flags, including all their full-support generators.

The independent arithmetic replay is `python -I verify_strict_joins.py`. It authenticates the mathematical equality theorem for graphs mapping into the thirteen-vertex host by its original Git blob. A standalone checkout may supply its location with `--classification path/to/Vega13-equality.md`. The companion `verify-sharp-hull-equality.mjs` proves equality on the base C; `verify-sharp-hull-joins.mjs` proves the weak controls and assesses the dimensions of the larger hulls.

For 1,070 of the 1,077 nonextremal flag-2 generators and every one of the 1,342 nonextremal flag-34 generators, an exact table or lottery defines a half at every vertex of the whole join. Every polarized slack is nonnegative, and the diagonal slack of v is positive. In the quadratic expansion, its coefficient is the square of its positive barycentric mass. Integrality of the certificate makes the conclusion strict for every such mass, however small.

The remaining seven flag-2 generators are numbers 2, 3, 37, 45, 123, 156 and 779 in the separately verified integer-cone packet. An exact collection of physical tables settles 5,856 of their 7,168 anchor-support presentations when v has positive coefficient. In each case two included indices give strictly positive polarized slack, and all controls on that table's declared face are nonnegative. The other 1,312 positive presentations have support inside one of these three induced graphs. Each graph maps into the original Vega13, and the checker tests every source edge. The table lists images in increasing order of the occupied original Vega16 site labels.

| Original mask | Images in Vega13 |
| --- | --- |
| 22510 | 0, 0, 10, 2, 5, 5, 8, 9, 11, 4, 7 |
| 22382 | 0, 0, 10, 2, 5, 8, 9, 11, 4, 7 |
| 22522 | 0, 10, 2, 2, 5, 9, 8, 9, 11, 4, 7 |

The authenticated theorem at c4ab6fac075b0885dd570397eb5a604dc8658514, `release/all-weightings/Vega13-equality.md`, Git blob 64e92b6e300ca963f58f6c3ecfdf475ed98369f5, characterizes equality for *any* positive-support homomorphism into that host. For each of the 1,312 presentations the checker reconstructs the exact union of occupied physical vertices and verifies it is not a complete five-cycle blow-up. Strictness follows directly from necessity in the cited classification; injectivity and reflection of nonedges are unnecessary.

In 36 of the 55 larger hulls from 5d0529081ab9045d0afb0752b439e18b57b8ca38, the original common table has a strictly positive diagonal slack for every nonsharp generator listed in the hull. At every point using one of those generators with positive coefficient this same quadratic argument gives strictness. Of these 36 hulls, 27 have affine dimension eleven in the full twelve-site simplex. The remaining 19 larger hulls retain their previously verified weak bound and are outside this supplementary equality assertion.

These are mathematical finite-certificate results on the higher sixteen-site host. They complement the submitted thirteen-site proof and the open forest for arbitrary weightings on the twelve-site mask.
