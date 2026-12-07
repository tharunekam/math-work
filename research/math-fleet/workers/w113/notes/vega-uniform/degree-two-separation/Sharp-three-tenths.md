# A sharp four-chromatic example at weighted minimum degree 3/10

Take two vertices \(u_i,v_i\), each of weight \(1/10\), in each of the five cyclic classes \(B_i\). Join consecutive classes completely. Add ten zero-weight vertices \(L_i,R_i\), with all subscripts modulo five. Join \(L_i\) to both members of \(B_{i-1}\) and to \(u_{i+1}\). Join \(R_i\) to \(v_{i-1}\) and both members of \(B_{i+1}\). The ghost-ghost edges are \(L_iR_{i-1},L_iR_{i+1},L_iR_{i+2}\).

The two classes seen by one ghost are nonconsecutive. For opposite ghost labels at cyclic difference one, the pairs of classes are disjoint. At difference two the two ghosts see opposite atoms of their common class. The ghost graph is bipartite, so the whole graph is triangle-free. Every positive vertex has weighted degree \(2/5\), and every ghost has weighted degree \(3/10\). The ordinary degrees are seven and six, respectively.

The positive support is a balanced complete pentagon blow-up. For fixed half mass, transferring mass between two partially filled classes gives a concave quadratic along the transfer interval, so some minimizer has two full classes and half of a third. The least unordered cost is \(1/50\).

A proper 3-coloring of the positive support has one of the following three forms up to cyclic rotation and permutation of colors. If all classes are monochromatic the pentagon has color sizes \(2,2,1\). If one class uses two colors, both neighbors use the remaining color and the other two classes must use the first two colors in opposite orders.

| Colors of the five positive classes, recorded as \((u_i,v_i)\) | Contradiction forced on the ghosts |
|---|---|
| \(00,11,00,11,22\) | \(L_0=0\) forces \(R_2=2\), then \(L_1=1\). Its neighbor \(R_3\) already has color 1. |
| \(01,22,00,11,22\) | Adjacent \(L_4\) and \(R_1\) are both forced to take color 2. |
| \(01,22,11,00,22\) | \(R_2=1\) forces \(L_0=0\). Independently \(L_3=0\) forces \(R_0=1\), then \(L_4=2\), then \(R_1=0\). The edge \(L_0R_1\) would be monochromatic. |

A proper 4-coloring has positive class colors \(00,11,00,11,22\), and the ghost pairs \((L_i,R_i)\) have colors \(00,11,02,13,22\). Thus the graph is four-chromatic. This attains the general \(3/10\) degree bound for a balanced-pentagon equality weighting on a non-\(C_5\)-homomorphic host. The four particular Vega degree polytopes have stronger bounds by their explicit primal/dual certificates.

## Proper finite blow-ups approaching equality

Replace each \(u_i,v_i\) by \(k\) vertices and each ghost by one, for any positive integer \(k\). The resulting finite triangle-free graph is four-chromatic: it maps to the 20-vertex graph and contains a copy by choosing one representative per fiber. Its order is \(n=10(k+1)\). Each ghost has degree \(3k+3\), and each positive-side vertex has degree \(4k+3\), so its minimum degree is exactly \(3n/10\).

Choose the five positive fibers \(u_0,v_0,v_1,u_3,v_3\), together with ghosts \(L_0,R_0,R_1,L_3,R_3\). These \(5(k+1)\) vertices induce \(2k^2+2k+2\) edges. Indeed the selected host parts have two positive-positive edges, two positive-ghost edges and two ghost-ghost edges. With \(\tau=1/(k+1)\), this gives the normalized upper bound \((1-\tau+\tau^2)/50\).

Conversely, take any half of the blow-up and express its selected proportions as a normalized host subweight. Discard its ghosts, losing mass \(d\le\tau\). Regard the surviving mass as a subweight of the original ten positive atoms with capacities \(1/10\), then fill to mass \(1/2\). The cost increase is at most \(d(1/2-d)+d^2/2\le\tau/2\): the first term bounds all edges to the added mass, and the second bounds its internal edges. Since the least balanced-pentagon cost is \(1/50\), the original half costs at least \(1/50-\tau/2\). The normalized sparse-half minima therefore tend to \(1/50\) strictly from below. In particular a uniform strict improvement for all four-chromatic graphs cannot extend to the closed minimum-degree threshold \(3n/10\).

Run **python3 -S verify_sharp_ghosts.py** for direct checks of all edges, all 90 positive-support 3-colorings and the finite half endpoints.

## Exact minimum for every integer fiber size

In fact **every** half of the finite graph has at least \(2k^2+2k+2\) edges, with equality as above. Work in unnormalized occupancy units, with capacities \(k\) at the ten positive labels, one at the ten ghosts, and total selection \(5k+5\). The cost is the sum of products over host edges. Holding a pair's sum fixed makes this quadratic concave in the transfer parameter, since its quadratic coefficient is zero for a nonedge and \(-1\) for an edge. Iterating cheaper endpoint moves leaves at most one partial label. All capacities and the total are integers, so its occupancy is also an integer. A ghost can never be strictly partial at such an endpoint.

For \(k\ge6\) choose five baseline positive labels \(T\) filled to \(k\), choose the subset \(J\) of selected ghosts, and write \(r=5-|J|\). For \(r>0\) add \(r\) units to a positive pivot outside \(T\); for \(r<0\) remove \(-r\) units from one member of \(T\); and for \(r=0\) use the baseline unchanged. This describes every endpoint: three full positive labels and one possible pivot would carry at most \(4k+10<5k+5\), while six full positives would exceed the target. The inequalities \(|r|\le5<k\) ensure feasibility throughout this stable range.

The cost is the integer quadratic
\[
 e(T)k^2+\left(e(T,J)+r\,|N(p)\cap T|\right)k
   +e(J)+r\,|N(p)\cap J|.
\]
Here the pivot terms vanish when \(r=0\). The verifier counts 1,036,224 policies and 380 distinct quadratics. After subtracting \(2k^2+2k+2\), all three coefficients in powers of \(k-6\) are nonnegative for all 380. This proves the lower bound simultaneously for every \(k\ge6\). The five smaller fibers are checked by enumerating all feasible endpoints in their own capacities; the respective minima are \(6,14,26,42,62\). The receipt includes all 380 coefficient triples and their multiplicities.

Run **python3 -S verify_sharp_ghost_minima.py** for the computation.
