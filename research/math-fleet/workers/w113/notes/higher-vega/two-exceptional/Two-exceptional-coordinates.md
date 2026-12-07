# Two arbitrary coordinates on every remaining Vega16 support

Let $m_G(w)$ be the minimum unordered edge energy of a half of the nonnegative normalized weights on the original sixteen-vertex Vega graph. Fix any one of the 108 supports left by the thirty Vega13 domain maps and the eleven double-apex-deletion maps. Pick two distinct vertices $i,j$ in that support. The masses on $i,j$ may be arbitrary, while the remaining sites in the support all have one common mass. Any group may have zero mass on the boundary, and the total is one. Then

$$m_G(w)\le \frac{27}{1352}=\frac1{50}-\frac1{33800}.$$

The 108 supports allow 9,104 choices of the two marked vertices. Both adjacent and nonadjacent choices are included. On the whole sixteen-vertex support, there are 120 choices and the stronger bound is

$$m_G(w)\le \frac{41}{2096}=\frac1{50}-\frac{23}{52400}.$$

These are upper bounds supplied by explicit allocations. On every other support, the preceding 30-domain native and 11-domain published-target results already give the usual weak threshold for arbitrary real weights. Together they give the sparse-half conclusion on every support whenever all but two of its positive vertex weights are equal. They also imply a sparse half in every finite graph mapping to the original host whose normalized fibre sizes satisfy the stated condition. For this last conclusion, pull the fractional selector back proportionally in each fibre. Its unordered cost can only decrease. Transfer mass between two fractional vertices until one reaches its box boundary, taking a nonincreasing endpoint of the concave quadratic along that segment. If one fractional site remains, discarding it leaves at least half the vertices rounded down and can only reduce the cost.

## All real capacities and the physical halves

Divide the support into the two singletons and their complement. Order these three nonempty groups by their common per-vertex masses, breaking ties arbitrarily. Write their per-vertex masses as $c_1\ge c_2\ge c_3\ge0$ in the chosen order and let $U_1,U_2,U_3$ be uniform on their first one, two and three groups. Let $n_k$ be the size of the corresponding union. The coefficients $n_1(c_1-c_2), n_2(c_2-c_3), n_3 c_3$ are nonnegative and sum to one. Their convex combination of $U_1,U_2,U_3$ equals the original weighting coordinate by coordinate. This describes the full closed parameter simplex as six closed triangles, including every boundary.

Each record contains a half at each of three physical corners. A word $17F+p+1$ uses all the available capacity on the original vertex mask $F$ and takes precisely the remaining required mass from original vertex $p$. The code $p=-1$ signifies that the full mask already supplies half. The verifier checks each box and each half-mass equality. The same convex combination of these three allocations is feasible for every capacity in their triangle. Internal nodes bisect the indicated edge at its exact affine midpoint and retain the third vertex. Both children are present and cover the entire parent, with no choice required on their common edge.

There are 54,624 original parameter triangles. The certificate uses 14,140 bisections, with maximum depth twelve, yielding 68,764 terminal triangles. The full sixteen-vertex support uses one affine selector in each of its 720 parameter triangles.

## Exact independent quadratic checks

The two verifiers reconstruct all 41 undirected edges in physical labels. At corner $i$ write the supplied selector $s_i=x_i/d_i$ with integers. The mixed numerator is

$$B_{ij}=\sum_{uv\in E(G)}(x_i(u)x_j(v)+x_i(v)x_j(u)).$$

For barycentric coordinates $\lambda_i$, interpolation gives unordered energy $\sum_{i,j}\lambda_i\lambda_j B_{ij}/(2d_i d_j)$. The JavaScript replay scales the six controls to one exact denominator and evaluates all three vertices, each interior edge maximum when it exists, and the stationary maximum in the open triangle when the restricted Hessian is negative definite. A semidefinite maximum on a flat direction reaches an edge as well. This gives the exact highest cost attained by the supplied affine selections, without floating point. The aggregate maximizer is in support 32735 with exceptional vertices 1 and 8. The search used different inequalities and a separate half-allocation implementation.

The independent Python verifier tests the nonnegative quadratic deficit at the claimed bound $P/Q$ by copositivity of the symmetric integer matrix

$$M_{ij}=2P d_i d_j-Q B_{ij}.$$

Positive diagonal rescaling preserves copositivity. It checks all one- and two-dimensional coordinate faces and the single possible strict interior minimum. Both verifiers check every physical half and the full support/pair/order inventory against the SHA-bound earlier mask census. The twelve numbered files are the original certificate data. The per-support output records sharper values where the original selectors provide them.

## Positive neighborhoods

For two normalized capacities $w,w'$, trim a half for $w$ to the new bounds coordinate by coordinate, then fill the lost mass from the unused $w'$-capacity. The lost mass is at most half their L1 distance. Trimming cannot increase cost. Along the straight-line refill the partial derivative for each vertex is its selected neighboring mass, which is at most the total selected mass, hence at most one-half. Consequently

$$m_G(w')\le m_G(w)+\tfrac14\lVert w'-w\rVert_1.$$

Every weighting within L1 distance $1/8450$ of the 108-support family therefore satisfies the usual threshold, with strict inequality at smaller distances. Around the full sixteen-site family the corresponding distance is $23/13100$. The perturbed weights need not retain the original support or any equalities between coordinates.

Run `node replay_extrema.mjs` to recompute the exact maxima and `python verify_integer.py` to check the stated rational bound independently. The files use the neighboring `bispo-domains/bispo-domains.json` for the original 108 masks.
