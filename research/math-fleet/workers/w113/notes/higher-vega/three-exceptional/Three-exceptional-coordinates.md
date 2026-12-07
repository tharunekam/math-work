# Three independently weighted vertices of the original Vega16

On the original sixteen-vertex Vega graph, select any three vertices. Let their weights be arbitrary and let the other thirteen share one common weight. For every nonnegative normalization of these four masses, the minimum unordered energy of a half satisfies

$$m(w)\le\frac{64217}{3214676}=\frac1{50}-\frac{1913}{80366900}.$$

This bound holds throughout the closed three-dimensional family for each of the 560 triples. The three vertices may have any adjacencies and any order of weights. In particular, the statement applies to positive weightings with four distinct coordinate values, including both increases and decreases relative to the thirteen-vertex mass. It also transfers to finite graphs mapping to the original Vega16 whose normalized fibre masses obey this condition.

## Parameter coverage

For a marked triple $u<v<w$, take four groups consisting of its three singletons and the remaining thirteen vertices. In each of the 24 possible weak orders of the four per-vertex masses, let $S_k$ be the union of the first $k$ groups and $c_k$ their ordered per-vertex values, with $c_5=0$. The mixture coefficients $|S_k|(c_k-c_{k+1})$ are nonnegative and sum to one. Mixing the four uniform distributions on $S_k$ with these coefficients recovers the original capacities. This gives 13,440 closed tetrahedra and includes every tie and zero mass.

A leaf records an actual half allocation on the original graph at each of the four corners. Its integer code is $17F+p+1$, where $F$ is the full-vertex mask and the pivot $p$ receives the remaining half mass. The value $p=-1$ means the full mask already supplies the required mass. At intermediate nodes both child tetrahedra use the physical affine midpoint of the stated edge and retain the two remaining vertices. This partitions their parent exactly. The certificate uses 10,832 edge bisections and 24,272 terminal tetrahedra, to depth eleven.

Inside each terminal tetrahedron take the affine combination of the four selected halves, using the capacity's own barycentric coordinates. Every coordinate stays within the original capacity bounds and the total selected mass stays one-half. On each terminal tetrahedron this produces a single explicit quadratic function of the barycentric coordinates.

## Rational arithmetic and interpretation

The standalone JavaScript checker reconstructs the physical adjacency in the original sixteen labels. It independently checks half mass, box bounds, the simplex partitions, and all ten polarized energy controls on each final tetrahedron. To bound the resulting polynomial it examines every nonempty face. On each face it evaluates the stationary point if it lies in the relative interior and its tangent Hessian is negative definite. Singular interior maxima extend along a flat direction to a proper face, and boundary values are included separately. The implementation uses integer determinants, including for the full three-dimensional stationary test. It finds the displayed upper bound as the exact maximum attained by the supplied selector functions. This is an upper bound for the optimal physical energy.

A second verifier works with the integer deficit matrix $2P d_i d_j-Q B_{ij}$ at the stated bound $P/Q$. Here $d_i$ is the integer scale of the half allocation at the $i$th corner, and $B_{ij}$ is the original directed-edge polarization of the corresponding integer numerators. The verifier checks copositivity using the coordinate faces and their interior minima. Positive rescaling of the coordinates leaves copositivity unchanged. Both verifiers bind the original Lean graph source and each certificate file by SHA-256.

The largest value for these particular selectors occurs on the triple $(0,9,11)$. The per-triple table records the independently computed maxima for all 560 choices. The full two-marked family has the stronger bound $41/2096$ in the preceding two-exceptional certificate.

## Full-dimensional neighborhoods

For any fixed three marked sites, an arbitrary normalized sixteen-vertex weighting is at L1 distance precisely $\sum_{v\ \mathrm{unmarked}}|w_v-\mu|$ from this family, where $\mu$ is the mean of its thirteen unmarked coordinates. Setting each of those weights to $\mu$ while retaining the three marked weights realizes that distance. Choosing a different mean could decrease the thirteen individual deviations by at most thirteen times the change, all of which would have to be absorbed by the marked vertices to preserve total mass.

Trimming and refilling a physical half changes the optimal energy upwards by at most one-quarter of the L1 perturbation. Consequently a deviation sum at most $1913/20091725$ for some triple suffices for the usual $1/50$ bound, strictly so at smaller distances. Individual triple maxima supply stronger radii for some triples.

Run **node replay_extrema.mjs** to recover the exact maximum, or **python verify_integer.py** to check its rational upper bound through the deficit inequalities.
