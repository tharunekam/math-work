# Exact class-size envelopes and the maximum missing mass in a five-cycle colouring

Fix \(|q-1/2|\le1/12500\), \(L=(5q-2)/25\), and \(0\le e\le1/4000000\). Suppose that a finite weighted graph \(G\) maps to \(C_5\) and \(\beta_q(G)\ge c=L-e\). The same statements apply to a \(C_5\)-supported graphon. In every such colouring the five class weights satisfy the following **sharp finite-error bounds**:
\[
 \begin{split}
      W&=(q+\sqrt{q^2-8c})/4,\\
      1-4W\ \le\ w_i&\ \le\
              q-\sqrt{(q-1+2W)^2+4c}.
 \end{split}
\]
Both extremes are attained by complete weighted five-cycle blow-ups. The total compatible missing edge mass \(M\) in the given colouring satisfies the **exact upper bound**
\[
                         M\le \frac{e}{q-2/5}.
\]
It is sharp at every admissible \(q,e\) on graphons, and is a supremum among finite weighted simple graphs. At a half this gives \(M\le10e\) with no higher order term. Equality for this upper bound forces all five class sizes equal and all five missing-pair integrals equal. In the near-extremal pointwise-degree regime where the [inverse theorem](Below-one-third.md) forces the original graph to map to \(C_5\), these statements apply directly to each maximal completion. The broader [sharp edit theorem](Sharp-edit-orders.md) allows actual incompatible edges.

## The convex region of admissible class weights

The [half-to-local transport and five-class stability estimates](Mean-shortfall-local-density.md) give \(199/1000\le w_i\le201/1000\) for every proper colouring of \(G\) under the stated hypothesis. Indeed the half minimum is at least \(1/50-99/10000000\); its complete host has at least the same minimum. Inside this box every minimum on the *complete* host is one of the ten directed selectors. Two-coordinate transfers give two full and one partial site; adjacent full sites or a third site adjacent to both full ones cost strictly more throughout this box and \(q\)-interval. For the directed edge \(i\to j\), with \(k\) nonadjacent to both, its cost is \(w_i(q-w_i-w_k)\). Necessarily each is at least \(c\), since \(G\) is a subgraph of that host. Conversely these ten inequalities suffice for the complete host. Each inequality is the hypograph constraint
\[
                 w_k\le q-w_i-c/w_i ,
\]
with strictly concave right hand side on positive weights. Therefore their intersection with the simplex and the given box is convex.

To optimize one coordinate, order the labels by the nonadjacency five-cycle and average a feasible vector with its reflection fixing that coordinate. Write the resulting tuple as \((A,B,C,C,B)\), \(A+2B+2C=1\). Both orientations between \(B,C\) imply \(\min(B,C)(q-B-C)\ge c\). With \(S=B+C\) this gives \(S(q-S)/2\ge c\) and \(S\le2W\). Thus \(A\ge1-4W\). At the attaining tuple take \(B=C=W,\ A=1-4W\). Then \(W(q-2W)=c\); the other inequalities hold because \(A\le W\) and \(A+2W>q\). Explicitly \(A(q-A-W)-W(q-2W)=(A-W)(q-A-2W)\ge0\).

For the upper bound the central pair gives \(C(q-2C)\ge c\), so \(C\le W\). The orientation with first site \(B\) and other full site \(A\) gives \(B(q-A-B)\ge c\). For fixed \(A\) the product decreases over the relevant range near \(B=1/5\). Thus substituting \(B_*=(1-A)/2-W\le B\) gives \(((1-A)/2-W)(q-A-(1-A)/2+W)\ge c\). Solving the quadratic on \(A<q\) gives the stated upper bound. It is attained at \(C=W,\ A=q-\sqrt{(q-1+2W)^2+4c},\ B=(1-A)/2-W\). Indeed \(A\ge C\ge B\): at \(A=W\), the product \(B_*(q-A-B_*)\) is at least \(W(q-2W)\) by the same factored comparison, and the product decreases with \(A\). In this order the two tight equations \(B(q-A-B)=c,\ C(q-2C)=c\) imply all other inequalities. All these constructed weights stay within the given box; for example \(0\le W-1/5=e/(\sqrt{(4/5-q)^2+8e}+(4/5-q))\cdot2<4e\), and the displayed upper formula stays within \(20e\) of \(1/5\) by rationalizing the square root. These optimizers prove sharpness. Their first derivatives agree with [the full first-order polytope](First-order-local-profiles.md).

## Why imbalance cannot increase the total missing mass

Put \(z_i=w_i-1/5\), \(h=\max|z_i|\), and \(u=5q-2\). Write \(D_{ij}\) for the missing mass on the compatible pair \(ij\). On each of the five compatible pairs choose the direction having the *lower complete cost*. Its complete cost is the mean of its two oriented costs minus half their absolute difference. The absolute difference on edge \(ij\) is
\[
                  |w_i-w_j|\,(w_i+w_j+w_k-q).
\]
The factor exceeds \(9/100\) throughout the box. Summing the chosen five complete costs therefore gives at most \(5L-(9/200)\sum_{i\sim j}|w_i-w_j|\), by the ten-cost spectral inequality. The sum of consecutive absolute differences is at least \(2h\), by taking both paths between a maximum and a minimum.

For every direction \(|\lambda_{ij}-u|=|z_i+z_k+u z_j|/w_j<13h\), since \(w_j\ge199/1000\). The actual costs subtract \(\lambda_{ij}D_{ij}\). The five lower bounds \(L-e\) now yield
\[
                  uM\le 5e-h(9/100-13M).
\]
The elementary ten-selector bound already gives \(M\le125e/12<1/1000\) here. Thus \(M\le5e/u\), strictly if \(h>0\). If equality holds the masses are balanced. On each pair either direction then gives \(uD_{ij}\le e\), and equality in the sum forces \(D_{ij}=e/u\) on each of the five pairs.

For sharpness put \(w_i=1/5\) and set every allowed rectangle to the constant \(1-e/L\). The original complete profile is multiplied by this constant and \(M=(e/L)/5=e/(q-2/5)\). Finite simple graphs approximate this kernel with the five classes forced by designated vertices as in [the earlier realization](Sharp-edit-orders.md). To preserve a weak lower bound \(L-e\) while approaching the sharp value, approximate from smaller positive missing parameters \(e'<e\) with cut error \(o(e-e')\). At zero the complete example is exact.

[Exact small integer replay](verify_exact_envelopes.mjs) · [Output](exact-five-cycle-replay.json).
