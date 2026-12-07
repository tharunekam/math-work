# Physical sparse halves on maximum-degree regions of Vega16

Let \(A\) be the original 16-by-16 zero-one Vega adjacency in [Vega16SupportLift](Vega16SupportLift.lean), and let \(w\ge0\) be any real weighting of its physical sites with sum one. A half is a vector \(0\le x\le w,\ \sum x=1/2\) and has energy \(x^\mathsf T A x/2\). If every one of the sixteen original neighbourhood masses \((Aw)_i\) is at most \(69/200\), there is a physical half of energy at most
\[
                    99940261/5000000000 < 1/50 .
\]
At the tighter bound \(11/32\) the cap is \(6368531/320000000\). At upper degree \(341/1000\), the cap is \(138522888907/7000000000000\). These are **upper** degree conditions, and the theorem also permits zero-weight sites. If some sites are unused, the upper row conditions as stated still include those sites. Every graph mapping to this weighted host, with the indicated pushed-forward capacities, has a half at the same bound, because a selector pulls back proportionally in each positive fibre and missing edges only lower its cost. For equal physical vertices the usual two-coordinate transfer gives a floor half.

The conditions include positive full-support examples with minimum degree below \(3/10\). For example the probability vector proportional to \((0,6,3,1,6,4,6,6,9,11,12,9,11,12,2,2)\) has maximum row \(17/50\) and minimum row \(29/100\). Mixing it in proportions \(9:1\) with the strictly positive regular vector below preserves the maximum bound and gives minimum degree less than \(3/10\).

There are additional independence-ratio certificates on all fifteen inclusion-minimal supports in [the residual fractional-colouring census](Residual-fractional-colourings.md). The four representatives are up to physical induced-graph isomorphism. On each such support the condition is imposed on **all independent sets**, with no degree requirement.

| Support representative | Number of isomorphic minimal masks | Maximum allowed independent mass | Physical half cap |
|---|---:|---:|---:|
| 22015 | 2 | \(19/50\) | \(198090341/10000000000\) |
| 22526 | 4 | \(9/25\) | \(48356893/2500000000\) |
| 24542 | 6 | \(9/25\) | \(99232687/5000000000\) |
| 56286 | 3 | \(9/25\) | \(69/5000\) |
| 56286 | 3 | \(3/8\) | \(7360871/384000000\) |

Each cap is strictly below \(1/50\). Above independent mass \(2/5\), the existing Razborov theorem gives the sparse half on all these supports. The intermediate independence range is only covered where another certified condition applies.

## The physical maximum-degree polytope

Let
\[
         R=(1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1),\qquad B=21A^{-1}.
\]
The original-edge checker verifies \(\sum R_i=62,\ AR=21\mathbf1,\ AB=21I\) with integer arithmetic. The packet gives every entry of the integer matrix \(B\). For an upper row bound \(p=P/Q>21/62\), write \(s=p\mathbf1-Aw\ge0\). The normalization of \(w\) is equivalent to \(R^\mathsf Ts=62p-21\), since \(A\) is symmetric and \(AR=21\mathbf1\). Thus before imposing \(w\ge0\) this is a simplex, whose vertex with slack concentrated on coordinate \(j\) has physical coordinate
\[
          w_i^{(j)}=\frac{P R_iR_j-(62P-21Q)B_{ij}}{21Q R_j}.
\]
The actual domain is its intersection with the sixteen halfspaces \(w_i\ge0\). In the independence cases start instead with the physical weight simplex and clip against every maximal independent set of the induced original graph. For mask 22015, for instance, there are eighteen such sets and 256 final vertices at the \(19/50\) cutoff.

The [exact verifier](verify_maximum_degree_portfolios.mjs) performs the clipping in homogeneous integer coordinates. A new ray appears at a section of an old edge with the clipping hyperplane. Two distinct existing rays are endpoints of an edge of the normalized polytope precisely when their shared active homogeneous rows have rank \(n-2\), where \(n\) is the number of physical coordinates. This characterization also applies inside a lower-dimensional affine hull using the full list of active rows. Even if a clipping plane contains an old vertex, that vertex is retained separately. Positive and negative signed integral row values give the crossing point by an exact linear combination, normalized by the gcd. Active-set rank is computed by integer elimination; each generated vertex product is checked to fit its exact integer representation. The domains above have full dimension in the mass-one hyperplane. This proves the enumeration for arbitrary real input weights, including all proper faces.

## From physical corner selectors to the entire polytope

The [policy packet](maximum-degree-policies.json) specifies finitely many permutations, selector rules and rational mixing weights. At a polytope vertex \(v\), each rule fills exactly half using distinct vertices in permutation order or in greedily chosen order, as recorded. The verifier executes its decisions with integer comparisons, checks every site capacity, and computes every unordered pair of vertices \(r,s\) of the capacity polytope. For selectors \(x_r,x_s\) its polarized value is \(x_r^\mathsf T A x_s/2\), using precisely the original Vega edges. The recorded bound is the largest of these values after averaging the policy distribution; same-ray cases are included.

For any \(w=\sum_r t_r v_r\), use \(x=\sum_r t_r x_r\) for a fixed policy. This lies under the actual capacities \(w\) and has mass exactly \(1/2\). Its average energy over the policies is bounded by the maximum recorded polarized value because the coefficients \(t_rt_s\) are nonnegative and sum to one. Some physical policy consequently supplies the claimed half. No graph homomorphism assumption on the residual cores enters this weighted calculation.

At \(69/200\) there are 1,730 original capacity vertices, 1,497,315 exact polarizations and eighteen policies. At \(11/32\) there are 777 original capacity vertices, 302,253 unordered polarizations and ten rationally weighted physical selection rules. The \(341/1000\) certificate uses three policies on 308 vertices and 47,586 polarizations. The [full replay](maximum-degree-replay.json) includes the exact intermediate vertex counts, worst physical corner pair and numerator and denominator for each of the eight continuous regions. The same source checks all fifteen isomorphism maps entry by entry against the original adjacency.
