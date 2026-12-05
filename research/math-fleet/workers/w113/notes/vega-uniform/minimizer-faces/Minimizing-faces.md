# The complete minimizing half sets at two Vega13 weights

Use FlatVega’s zero-based vertex order. Write \(E(x)=\sum_{\{i,j\}\in E}x_ix_j\), with each of the 28 edges taken once. For positive capacity numerators \(q_i\) and total \(Q=\sum q_i\), the feasible unnormalized halves have \(0\le x_i\le q_i\) and \(\sum x_i=Q/2\). The normalized physical weight is \(x/Q\), with unordered energy \(E(x)/Q^2\).

| Capacity numerators | Least normalized energy | All minimizing components | Number of extremal halves |
| --- | --- | --- | --- |
| Thirteen ones | \(3/169\) | 24 disjoint closed line segments and 28 isolated points | 76 |
| \((1,3,3,1,3,4,4,3,4,4,3,1,1)\) | \(22/1225\) | Eight disjoint closed line segments | 16 |

Each uniform segment has normalized \(\ell^1\) length \(1/13\). Each regular segment has normalized \(\ell^1\) length \(1/35\). The file `faces.json` gives every endpoint, every segment with both endpoint IDs, and every isolated point. It encodes a physical representative with integral doubled coordinates and denominator \(2Q\). For example, \((2,2,2,0,0,0,2,1,0,0,2,2,0)/26\) is a minimizing uniform half.

The vertex order and all 28 edges come from the registered `UniformTwo.lean` source at `b6416c34b89a5b885279e51bd470d4348ccacc35`. Its original Lean 4.33.1 run checked the finite endpoint minimum. The regular capacities and primitive graph match the sources bound by the original weighted-policy bridge at `0a630a231011651cbe0963ecf86124c1d4ea15a7`. Both output files name the full SHA-256 digests. [Original uniform endpoint kernel](https://github.com/tharunekam/math-work/actions/runs/47547083750) · [Regular physical source](https://github.com/tharunekam/math-work/commit/0a630a231011651cbe0963ecf86124c1d4ea15a7)

## Why a finite test determines the whole real minimum set

Assign the coordinates of a feasible half to three sets. Let \(F\) contain the coordinates equal to capacity, let \(I\) contain those strictly between zero and capacity, and set all others to zero. Both \(Q\) are odd, so \(I\) is nonempty. With \(q(S)=\sum_{i\in S}q_i\), the relative interior exists exactly when
\[
 0<r=Q/2-q(F)<q(I).
\]
Its dimension is \(|I|-1\), since it is the intersection of an open box with one mass equation.

If \(i,j\in I\), both signs of a small mass transfer \(x\mapsto x+\delta(e_i-e_j)\) remain feasible. Set \(d_i(x)=\sum_{v\sim i}x_v\). The exact change in the unordered energy is
\[
 \delta(d_i(x)-d_j(x))-\mathbf1_{\{i,j\}\in E}\delta^2.
\]
An adjacent pair strictly decreases energy for at least one sign of \(\delta\). For a nonadjacent pair with different neighbor masses, choose the sign opposite the linear coefficient. Thus at a minimizer \(I\) is independent, and all \(i\in I\) have a common full-neighbor mass \(d=\sum_{v\in F,\,v\sim i}q_v\). The conclusion also holds trivially when \(I\) is a singleton.

For an independent \(I\) with this common value, every point on the closed face has exactly the same energy
\[
 E_F+r d,\qquad E_F=\sum_{\{i,j\}\in E,\,i,j\in F}q_iq_j .
\]
The feasible set is compact and the energy is continuous, so it suffices to compare this rational quantity on all feasible pairs \(F,I\) meeting the two necessary conditions. Every attaining face is included in the answer. Each minimizer belongs to the relative interior of exactly one such face.

## Exact arithmetic and cross-checks

The primary computation uses bit masks for disjoint \(F,I\), full-neighbor weights, and integer arithmetic for \(2E_F+2rd\). It enumerates physical box endpoints independently by choosing a pivot and the set of full coordinates. At an endpoint the doubled coordinates are integral. The direct 28-edge evaluation on those coordinates gives minima 12 and 88 at the uniform and regular capacities, respectively.

| Check | Uniform | Regular |
| --- | ---: | ---: |
| Feasible endpoint policies with genuinely fractional pivot | 12,012 | 10,722 |
| Feasible relative interiors with an independent free set | 123,088 | 107,320 |
| Relative interiors with equal marginal cost on free vertices | 34,256 | 19,352 |
| Minimizing zero-dimensional faces | 76 | 16 |
| Minimizing one-dimensional relative interiors | 24 | 8 |
| Minimizing relative open faces of dimension at least two | 0 | 0 |

A separate pass examines all \(3^{13}=1{,}594{,}323\) ternary assignments at each capacity. It computes full-neighbor weights directly from the edge list. On each eligible stationary face it chooses the strictly interior point \(x_i=rq_i/q(I)\) for \(i\in I\). It evaluates the original edge polynomial in integer coordinates scaled by \(2q(I)\) and checks the exact same list of faces.

A third comparison evaluates every midpoint of distinct optimal endpoint pairs. In each case a minimizing midpoint determines precisely one of the listed two-free-coordinate faces. The direct edge evaluation and full-face enumeration give the same segments. Each nonisolated endpoint has degree one in this incidence list. Distinct relative open faces of the same polytope cannot intersect, and their incident endpoint data show that the closed segments are pairwise disjoint.

## The eight regular segments

Keep coordinates in \(F\) at capacity and all coordinates outside \(F\cup I\) at zero. The two coordinates in \(I\) range over their interval with total \(r\), then divide all coordinates by 35.

| Full vertices \(F\) | Free vertices \(I\) | \(r\) | \(d\) |
| --- | --- | ---: | ---: |
| 2, 3, 5, 8 | 7, 10 | \(11/2\) | 4 |
| 0, 1, 6, 9 | 7, 10 | \(11/2\) | 4 |
| 6, 8, 10, 11 | 1, 2 | \(11/2\) | 4 |
| 0, 3, 4, 6, 8, 10, 11 | 1, 2 | \(1/2\) | 8 |
| 5, 7, 9, 12 | 1, 2 | \(11/2\) | 4 |
| 0, 3, 4, 5, 7, 9, 12 | 1, 2 | \(1/2\) | 8 |
| 2, 3, 4, 5, 8, 11, 12 | 7, 10 | \(1/2\) | 8 |
| 0, 1, 4, 6, 9, 11, 12 | 7, 10 | \(1/2\) | 8 |

Every free vertex listed in this table has capacity 3. Moving between a segment’s endpoints transfers exactly \(1/2\) in unnormalized coordinates. Complementing a half within the regular capacity exchanges the four \(r=11/2\) segments with the four \(r=1/2\) segments.

## Components up to graph symmetry

The original labeled graph has eight automorphisms, all of which preserve the regular capacities. Its eight regular minimizing segments form two orbits of four. Complementation within the regular capacity exchanges the two orbits. The 24 uniform minimizing segments form four orbits of respective sizes 8, 8, 4 and 4. The 28 isolated uniform points form four orbits of sizes 8, 8, 8 and 4.

Run `node component-symmetries.mjs` for the complete vertex permutations and orbit memberships in `component-symmetries.json`. The enumeration maps vertices bijectively and preserves adjacency to every previously assigned vertex. It checks that every resulting component lies in the complete certified face list and that each source component occurs once.

## A direction of increasing minimum at the regular center

Put \(a=(-2,1,1,-2,4,0,0,1,0,0,1,-2,-2)\). For \(0\le t\le1\), take capacities \((2q+ta)/70\). The least unordered energy of a real half at these capacities is
\[
 \frac{\min(88+8t,\;104-32t)}{4900}.
\]
The unique maximum on this path is \(114/6125\), at \(t=2/5\).

For any fixed capacities, repeatedly transfer mass between two fractional coordinates. Along each transfer the unordered energy is an affine or concave quadratic function, so at least one boundary endpoint has no greater cost. The number of fractional coordinates decreases after each transfer. This proves the sufficiency of full-set/pivot policies even when some capacities vanish. If a minimizing half is already binary, a full positive vertex can serve as the pivot with its residual equal to capacity.

With unnormalized mass 35, an admissible policy with full set \(F\) and pivot \(p\) has residual \(35-\sum_{i\in F}(2q_i+ta_i)\). Its feasibility interval follows from two affine inequalities. Its energy is one quadratic polynomial in \(t\). All 53,248 symbolic coefficient triples agree with direct evaluations of the 28-edge objective at three distinct rational arguments, for 159,744 independent identities. The audit considers all 53,248 pairs \(F,p\) with \(p\notin F\), of which 12,624 are feasible somewhere. It compares against \(88+8t\) on \([0,2/5]\) and \(104-32t\) on \([2/5,1]\). The respective counts are 12,174 and 10,696 nonempty intersections. In addition to endpoint evaluations, the test checks 304 and 116 strict interior critical points of upward-opening differences using cross-multiplied integers.

The full set \(\{2,6,8,10,11\}\), mask 3396, with pivot 1 and residual 5 attains the first polynomial. The full set \(\{4,6,8,9\}\), mask 848, with pivot 5 and residual \(5-4t\) attains the second. Both are feasible throughout \([0,1]\).

Run `node classify.mjs faces` or `node classify.mjs ascent` from this directory. The former output matches `faces.json` and the latter matches `regular-ascent.json`. The adjacency and weights are bound to the recorded Vega13 Lean sources. These two files record direct exact arithmetic and the real minimizing-face argument above.
