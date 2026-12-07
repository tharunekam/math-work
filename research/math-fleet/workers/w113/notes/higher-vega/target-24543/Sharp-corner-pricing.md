# Exact sharp-corner pricing on target 24543

The physical sites are $0,1,2,3,4,6,7,8,9,10,11,12,14$ in the original Vega16 order. The program `audit-sharp-prices.mjs` reads the original adjacency and the exact weight polytope for this mask. Its 512 vertices are the base vertices before imposing owner-specific price rows. Exactly 62 attain unordered sparse-half energy $1/50$, one per induced pentagon with equal weights. Every other base vertex has minimum at most $3/250$. These corner costs alone give no bound in the interior.

For a vertex $v$ with integer capacities $w_i$ and total $d$, encode a half by an integer vector $y$ whose coordinates total $d$ and satisfy $0\le y_i\le 2w_i$. The physical half is $y/(2d)$. Enumerate a full set of coordinates and one possible residual pivot. The mass-preserving transfer between two fractional coordinates is affine for a nonedge and concave for an edge. It therefore suffices to minimize over these box endpoints. Pure full-set endpoints appear once, with no pivot.

At a balanced pentagon, the ten endpoint choices each put two units at the vertices of an independent pair and one unit at an allowed third vertex. Their physical normalization is $y/10$. For two such corners $a,b$, the unordered mixed energy is $y_a^{\mathsf T} A y_b/200$. Thus its scaled target is four. On 283 of the 1,891 distinct corner pairs the minimum over all 100 choices is exactly four. For each such pair, equality forces a bijection between the ten choices at its endpoints. Every positive term of any feasible lottery must respect those bijections.

For one maximum independent owner $I$, retain the pentagons that meet $I$ in two vertices. Their balanced capacities are genuinely in the closed owner domain. Propagate each of the ten choices in a connected component of the forced-pair graph. Within the component, if a row has minimum four over the remaining labels, discard all labels whose cost on that row exceeds four. Repeat until stable. This step only discards labels that could never receive positive probability.

**Seventeen owners have a two-term solution on all of their sharp corners.** Each has one forced component and two surviving labels. Their equal mixture meets all original ordered corner-pair tests, and therefore the corresponding selected halves extend by convex interpolation to the entire hull of these particular sharp corners. The other three owners have exact dual obstructions to a single common quadratic interpolation chart.

| Owner mask | Sharp corners | Forced components | Options checked after pruning | Lower excess over the scaled cap |
| --- | ---: | ---: | ---: | ---: |
| 2272 | 37 | 2 | 20 | 1 on one row |
| 4110 | 32 | 3 | 200 | 1 in the sum of four rows |
| 4124 | 33 | 3 | 200 | 1 in the sum of four rows |

The same obstruction holds on explicitly listed subsets of 11, 16, and 15 sharp corners, respectively. Those reduced domains have only 3, 200, and 400 necessary label combinations. Any cone containing an entire listed subset requires a subdivision for a common interpolation proof.

The obstruction uses the original pair costs, with integer weights and no numerical optimizer in the verifier. It applies even to an interpolation chart using arbitrary real half-vectors at a sharp corner. At a minimizer, the strictly fractional coordinates span an independent set since the mass-preserving transfer along an edge is strictly concave. The energy is affine on the minimal feasible box face, so that face's endpoints are also minima. Each minimizing half is therefore a mixture of the ten endpoint choices. For two distinct corners one can refine each term into independently sampled endpoint choices preserving its mixed cost. The diagonal remains sharp for every realized choice. The forced-pair and integer dual argument now applies as above.

This diagnostic distinguishes an intrinsically infeasible single chart from a poor policy menu. It does not rule out a subdivision of any of the three owners and does not certify a forest root without its own original exact verification. Run `node audit-sharp-prices.mjs` to replay all corner minima, constraints, and integer witnesses against stock `weightPoly` and `blocks`.

The original price rows resolve the sharp-corner obstruction in every one of the 238 exceptional cones. Run `node sharp-root-menus.mjs` for the compact two-policy data. On each corner the independent owner fills both of its pentagon coordinates. The two eligible choices for the remaining unit can be assigned consistently across the cone by solving binary parity constraints. The program then checks every polarized corner pair directly. Nineteen cones have no sharp corners. The others have between three and sixteen. These menus give starting choices for the remaining physical rays.
