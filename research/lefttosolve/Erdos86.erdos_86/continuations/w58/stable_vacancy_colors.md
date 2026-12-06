# Covered coordinate faces from stable colors on cube edges

In any sequence of square-free cube graphs give each physical edge one of \(r\) fixed colors. Write \(C_i(x)\) for the color of the edge in direction \(i\) at vertex \(x\), so \(C_i(x)=C_i(x^i)\). Fix any probability law \(\pi\) on axes, writing \(a=\max_i\pi_i\). Use independent axes \(i,j\) from \(\pi\) and uniform \(x\). Set
\[
 p=\mathbb E f_i(x),\quad e=\Pr[C_i(x)\ne C_i(x^j)],\quad
 \delta=\Pr[i\ne j,\ \text{the }ij\text{ square at }x\text{ is empty},\
                       C_i(x)=C_j(x)].
\]
If \(a,e,\delta\to0\), there are actual coordinate faces of dimension tending to infinity, with **no empty squares** and ordinary edge density at least \(p-o(1)\). In particular \(\limsup p\le1/2\). This applies to arbitrary original graphs satisfying the square-free condition; their densities need not converge, and the axis frequencies may be nonuniform. Identical assertions hold along any subsequence on which the hypotheses hold.

For uniform axes, color rules given by private adaptive decision trees with mean query cost \(o(n)\) satisfy the stability hypothesis: changing one uniformly random input bit can affect the output only if the decision path queried it. More generally it suffices that the total \(\pi\)-mass of the distinct coordinates read on the original path tends to zero in expectation. Use bits transverse to the marked axis, or otherwise require the resulting edge label to agree at its endpoints. Thus arbitrarily chosen finite color rules of this type with asymptotically no same-color empty pair suffice for covered subface extraction. Existence of such rules for an unrestricted extremizing sequence remains open.

## Colors specified independently at the two endpoints

The limit theorem also holds for arbitrary root-dependent colors \(A_i(x)\) in the same \(r\)-color palette, even if \(A_i(x)\ne A_i(x^i)\). Suppose only that their transverse change probability \(e_0=\Pr[i\ne j,\ A_i(x)\ne A_i(x^j)]\) and their monochromatic vacancy rate \(\delta_0\) tend to zero. Order the colors once and assign the physical edge the smaller of its two endpoint colors. This gives the original hypotheses with
\[
                            e\le 2e_0,\qquad \delta\le4\delta_0+4e_0 .
\]
Indeed the ordered pair of endpoint colors of an \(i\)-edge changes upon a transversal \(j\)-step only if one of the two endpoint tests changes; their total probability is at most \(2e_0\). This also bounds changes of the minimum. On a marked square outside the two such failure events (one for each direction), each ordered pair is the same on its two parallel edges. If the minima coincide, choose the \(i\)-bit at which its endpoint realizes this minimum, and independently the \(j\)-bit for the other edge. At the resulting corner the two original root colors agree. One or more of the four corners therefore witnesses a monochromatic vacancy whenever the square is empty. Uniformity of the root gives the factor four. This shows that a slowly varying proper coloring of each vertex's **own vacancy link** suffices, even before the colors are made to agree across the ends of an edge.

## A finite bound

For \(m\ge2\) and \(0<\eta\le1\), put
\[
 B=\binom m2 2^{m-2},\quad M=\eta^{1-m},\qquad
 E=\left[\tfrac12 M m(m-1)+m(m-1)\eta^{-m}\right]e,\quad
 L=r\eta+M\binom m2 a+E.
\]
There are two useful consequences:
\[
 p\le\tfrac12+L+\tfrac12\sqrt{m^{-1}+M\delta+E}.                    \tag{1}
\]
If \(p>L+B(M\delta+E)\), there is a completely covered coordinate \(m\)-face of edge density at least
\[
                        p-L-B(M\delta+E).                             \tag{2}
\]
A more general existence criterion for a covered face, independent of \(p\), is
\[
         1-r\eta-M\binom m2a-B(M\delta+E)>0.
\]
When this holds, (2) is valid also when its right side is nonpositive.

In particular for every fixed excess \(\varepsilon>0\) and finite \(r\) there is a positive \(c(\varepsilon,r)\) such that \(p\ge1/2+\varepsilon\) forces \(e+\delta+a\ge c(\varepsilon,r)\). Equation (1) supplies explicit constants, for example by taking \(m=\lceil4/\varepsilon^2\rceil\) and \(\eta=\varepsilon/(8r)\). The bound quantifies a simultaneous limitation on transverse stability and the same-color error.

For uniform axes this has a Walsh interpretation. Put \(I_{ib}(x)={\bf1}[C_i(x)=b]\), with coefficients in the uniform \(\{\pm1\}\) character basis. Exactly
\[
      e=\frac2n\mathbb E_i\sum_{b,S}|S|\,\widehat I_{ib}(S)^2 .
\]
For general weights replace \(|S|/n\) by \(\sum_{j\in S}\pi_j\). This follows by Parseval after comparing a label at the two ends of a random transverse step; the sum of squared indicator differences equals two precisely when the color changes. The total Fourier mass summed over all colors of a row is one. Thus a fixed superhalf density and a vanishing monochromatic vacancy error force a positive amount of label Fourier mass at levels of order \(n\), for any fixed palette under uniform axes. The same statement holds for unconstrained endpoint colors in the preceding section, since their uncounted own-step probability is at most \(a\). Conversely, error-\(o(1)\) approximations to the labels by such stable rules suffice: changing a label on a fraction \(h\) of \((x,i)\) increases the transverse change and monochromatic error probabilities by at most \(2h\) each.

## A change of sampling measure

Sample a root \(x\) and an ordered iid tuple \(I=(i_1,\ldots,i_m)\) with law \(\pi^m\), allowing repeats. At \(x\) define \(\alpha_b(x)=\sum_{i:C_i(x)=b}\pi_i\). Weight the tuple and root by
\[
   W(x,I)=\sum_{b=1}^{r}
    \frac{\prod_{u=1}^m{\bf1}[C_{i_u}(x)=b]}
         {\max(\alpha_b(x),\eta)^{m-1}}.
\]
This nonnegative weight is bounded by \(M\). Conditional on \(x\), its expectation is
\(\sum_b\alpha_b(\alpha_b/\max(\alpha_b,\eta))^{m-1}\), between \(1-r\eta\) and 1. For \(P_x(I)=m^{-1}\sum_u f_{i_u}(x)\), conditioning on a specified tuple axis in the same way gives
\(\mathbb E W(x,I)P_x(I)\ge p-r\eta\). The probability of a repeated axis is at most \(\binom m2a\), hence its weighted contribution is at most \(M\binom m2a\).

Let \(y\) be obtained from \(x\) by flipping each tuple coordinate independently with probability one half, counting multiplicities. Conditional on \(I\), \(x\) and \(y\) have the same uniform law. We claim
\[
                      \mathbb E|W(x,I)-W(y,I)|\le E.                   \tag{3}
\]
At every intermediate flip of the random path the vertex is uniform conditional on the axes and earlier flip decisions. For one tuple member, its own step cannot change its label. Each other step changes it with probability \(e/2\), since the two sampled axis labels are independent before weighting, even if they occasionally coincide. Union bounding over all members costs at most \(m(m-1)e/2\) in probability, and a change of their indicated colors costs at most \(M\). For their weights,
\[
 \mathbb E\sum_b|\alpha_b(x)-\alpha_b(y)|
 \le2\Pr[C_j(x)\ne C_j(y)]\le m e
\]
with an extra independently chosen axis \(j\). The cutoff function \(t\mapsto\max(t,\eta)^{1-m}\) is \((m-1)\eta^{-m}\)-Lipschitz. Together these bounds give (3).

Write \(D\) for the distinct-tuple event. On \(D\), varying the flips uniformly samples the actual coordinate face \(F(x,I)\). Because \(\mathbb E W(y,I)P_y(I)=\mathbb E W(x,I)P_x(I)\), inequality (3) shows
\[
                        \mathbb E[{\bf1}_D W(x,I)p_F]\ge p-L .
\]
Sample a uniformly random pair of distinct tuple *positions*. If the square at \(y\) is vacant on \(D\), a nonzero \(W(y,I)\) requires the two physical edge colors there to agree. Their axes are independent before imposing \(D\). Hence the same change of weight gives
\[
                        \mathbb E[{\bf1}_D W(x,I)v_F]\le M\delta+E .
\]
This is the key point where the color test at one root becomes an assertion about the whole sampled face.

For a square-free \(m\)-face, the signed row Gram bound is
\((2p_F-1)^2\le 1/m+v_F\): off the diagonal its entries equal empty minus opposite-two square fraction, while Jensen on the mean of the signed rows gives the left side. Weighted Cauchy and \(\mathbb E[{\bf1}_D W]\le1\) prove (1). A face with a vacancy has \(v_F\ge1/B\). Removing all such faces costs at most \(B(M\delta+E)\) in both mass and weighted density. This proves (2) and the existence criterion. For the limit theorem fix \(m\), use arbitrarily small \(\eta\) and then sufficiently large \(n\), and let \(m\) grow diagonally; for example take \(\eta_m=1/(r m^2)\) and choose successive tails making all finite errors in (2) at most \(1/m\). The mass criterion guarantees a covered face even at small \(p\).

These conditions apply to the examples in vacancy_scale_transition.md. Color each main direction by its selector layer's \(X/Y\) class, assign either color to the other directions, and keep these colors independent of their own edge bit. Every empty pair has different colors. Only the \(o(n)\) selector coordinates can alter the label of a fixed main edge. They therefore exhibit actual covered, half-density subfaces despite the constant \(1/8\) vacancy table on every prescribed range of larger random face dimensions.

The accompanying exact checks use labelled edges and the literal rooted cube law. They include 349,200 graph inequalities, 196,526 positive comparisons to the actual best covered restriction, and exhaustive checks of the local endpoint-color reduction. They test the cutoff reweighting, transport of the root to a random face vertex, and both density and vacancy inequalities without assuming a favorable limiting graph.
