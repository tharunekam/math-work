# A physical Klein edge-fibre quotient has at most one nontrivial vertex symmetry

Under the six-fixed-direction Klein hypotheses of the [cyclic group theorem](CYCLIC-VERTEX-GROUP.md), the order of the vertex symmetry group is at most two. This follows by ruling out both vertex permutations of order four using only incidence moments. The argument needs no choice of Klein coordinates for the sixty moving directions.

A generator of order four acts either as a 4-cycle or as a 4-cycle with a disjoint transposition. The earlier vertex parity test gives twelve or eight possible invariant vertex partitions, respectively. The normalizer of the cyclic subgroup has order sixteen in both cases. Under these relabellings it suffices to check three marked partitions in the first case and two in the second.

Let the five orbits of the fifteen edge fibres be L₁,…,L₅, of sizes 1,2,4,4,4. Enumerate orbits of all six-edge supports under the generator. Select any subset of the orbits of size one or two, subject to pair capacities, the total of twenty supports and the maximum common size four for any two supports. If k more orbits are required they all have size four. For a representative of the hth such orbit, put tₕᵢ equal to its number of edges in Lᵢ.

Every edge fibre occurs in eight of the twenty nonvertex supports. Every two distinct fibres occur in four supports over the vertex and nonvertex supports combined. These facts determine the first and second moments from the selected short orbits. Within Lᵢ subtract the contribution of the selected short and vertex supports from the required count over its unordered pairs, then divide by four to obtain Bᵢ = Σₕ binom(tₕᵢ,2). Subtract the short orbits' contribution from 8|Lᵢ| and divide by four to obtain Aᵢ = Σₕ tₕᵢ. Across Lᵢ×Lⱼ the analogous residual pair total divided by four gives Dᵢⱼ = Σₕ tₕᵢtₕⱼ.

For each column the verifier tries all multisets of k integers from 0 through |Lᵢ| with these two moments. Only seventeen short-orbit choices survive. All occur in one marked vertex partition and have k = 4. Their five column vectors would have a 5×5 Gram matrix with diagonal Aᵢ+2Bᵢ and off-diagonals Dᵢⱼ. Because the columns have four entries this determinant must be zero. The complete determinant distribution is

| Determinant | Number of choices |
|---:|---:|
| −1,152 | 4 |
| −360 | 2 |
| −144 | 1 |
| 288 | 1 |
| 1,152 | 9 |

As a positive control, use the actual support orbits from the published Banakh–Hetman–Ravsky design under a vertex 4-cycle on its quotient. Its actual two short orbits and four full orbits survive, and the Gram matrix computed directly from those four supports agrees entry for entry with the residual formula, with zero determinant. The physical section parity hypothesis distinguishes this control from the five rejected arrays.

Run `node order-four-gram.mjs` in this directory. The [finite receipt](order-four-gram-receipt.json) includes every marked vertex partition, determinant histogram and the positive-control Gram matrix.
