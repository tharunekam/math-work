# All first-order class and missing-pair profiles near a sharp local density

Fix \(|q-1/2|\le1/12500\). Take the weighted graphs and hypotheses of [the sharp edit estimates](Sharp-edit-orders.md). Let \(\epsilon\downarrow0\) be an allowed deficit, so \(\beta_q(G)\ge L(q)-\epsilon\). Use any actual colouring minimizing incompatible edge mass. On each compatible pair \(i\sim j\) let \(D_{ij}\) be its unordered missing mass. The complete set of possible subsequential limits
\[
          Z_i=\lim (w_i-1/5)/\epsilon,\qquad
          d_{ij}=\lim D_{ij}/\epsilon
\]
is the following polytope in ten coordinates. The labels are in five-cycle order, \(u=5q-2\), and \(k\) denotes the unique label nonadjacent to both endpoints of a directed edge \(i\to j\):
\[
  \sum_iZ_i=0,\qquad d_{ij}=d_{ji}\ge0,\qquad
  (3/5-q)Z_i+\tfrac15 Z_k+u\,d_{ij}\le1
               \quad\text{for all ten } i\to j.
\]
Every point is realized along ordinary finite triangle-free graphs of minimum degree greater than one third, in which all homomorphisms to the five-cycle give the same partition up to automorphism. The upper bound allows the more general mean-shortfall or one-sided-edit hypotheses. The normalization uses the *allowed* deficit \(\epsilon\), which may exceed the actual deficit. This convention includes interior points of the polytope.

## Necessity and realization

The [edit theorem](Sharp-edit-orders.md) bounds the incompatible mass by \(O(\epsilon^{3/2})\), the missing mass by \(O(\epsilon)\) and every class displacement by \(O(\epsilon)\). The directed selector has complete cost \(w_i(q-w_i-w_k)\) and loses exactly \(\lambda_{ij}D_{ij}\) from missing edges, where \(\lambda_{ij}=(q-w_i-w_k)/w_j=u+O(\epsilon)\). Its extra-edge contribution is between zero and \(O(\epsilon^{3/2})\). Expanding the complete cost gives
\[
 L(q)-(3/5-q)(w_i-1/5)-\tfrac15(w_k-1/5)
            +O(\epsilon^2).
\]
Each true selector costs at least \(L(q)-\epsilon\); divide by \(\epsilon\) and take the limit. This proves necessity for any minimizing partition.

Conversely take any point of the displayed polytope and small \(a>0\). Use class masses \(1/5+aZ_i\), and on the rectangle \(i,j\) set its graphon value to \(1-a d_{ij}/(w_iw_j)\). All values lie in \([0,1]\) for sufficiently small \(a\). The actual missing masses are exactly \(a d_{ij}\). On this kernel all costs depend only on the five selected class masses. Concave two-coordinate transfer gives a minimizer with at most one partial class. For small \(a\) its support has exactly two full classes and one partial class. Adjacent full classes cost close to \(1/25\); two nonadjacent full classes and a third adjacent to both also cost close to \(2L(q)\). Both possibilities exceed the least of the ten directed selectors by a fixed gap throughout the stated \(q\)-interval. Thus the true minimum is exactly their minimum. The ten linear constraints give \(\beta_q\ge L(q)-a-O(a^2)\).

For ordinary graphs choose rational approximations to the five weights with error \(o(a^2)\), use five large parts, and fill each allowed rectangle with its indicated edge probability independently. The weights, each missing mass, and the cut distance to the desired kernel can be made accurate to \(o(a^2)\) at once, by finite-part sampling and concentration. Fill the edges to one fixed universal neighbouring vertex in each class as in [the sharpness construction](Sharp-edit-orders.md), affecting only \(O(1/n)\) of the total mass and preserving triangle-freeness. All homomorphisms now recover precisely these five classes. Since the expected degrees are \(2/5+O(a)\), the order can also be chosen to make every degree exceed \(n/3\). Take \(\epsilon=a+O(a^2)\) large enough to cover the actual deficit; then all the required normalized limits are the prescribed coordinates. At \(Z=d=0\) the original balanced example works exactly.

## Sharp one-coordinate constants

With \(t=3-5q\), every class has
\[
  -\frac{20}{1+t}\ \le\ \liminf\frac{w_i-1/5}{\epsilon}
  \ \le\ \limsup\frac{w_i-1/5}{\epsilon}
  \ \le\ \frac{10(1+2t)}{(2-t)(1+t)}.
\]
Both endpoint constants are attained in complete five-cycle blow-ups, without any missing edges. At \(q=1/2\) they give exactly \(-40/3\) for a small class and \(80/9\) for a large class, in units of the half deficit.

Indeed set \(d=0\) when optimizing a single class, since dropping nonnegative \(d_{ij}\) only relaxes the inequalities. Write \(y_i=Z_i/5\), and use the nonadjacency cycle as the order on the five labels. Each neighbouring pair in this order satisfies \(t y_i+y_j\le1\) in both directions. Reflect about site 0 and average, preserving \(y_0=A\). The five entries become \((A,B,C,C,B)\), with \(A+2B+2C=0\). Adding the two inequalities between \(B,C\) gives \(A\ge-4/(1+t)\). From \(A+tB\le1\) and \(C\le1/(1+t)\) obtain \(A\le2(1+2t)/[(2-t)(1+t)]\). For the minimum use \(B=C=1/(1+t)\). For the maximum use \(C=1/(1+t)\) and \(B=-A/2-C=-(3+t)/[(2-t)(1+t)]\). Both vectors satisfy all ten constraints for the present range of \(t\). These constructions and the realization proof establish sharpness simultaneously with the full polytope.

Summing all ten original inequalities gives \(\sum_{ij}d_{ij}\le5/u=1/(q-2/5)\), recovering the sharp total missing-mass coefficient. Taking \(Z=0,\ d_{ij}=1/u\) on every compatible pair attains it. The [integer replay](verify_sharp_edits.mjs) includes the two extreme class directions at a half.
