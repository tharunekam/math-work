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

## A sharp local signed-square bound for any palette

There is a much shorter finite density obstruction, even for arbitrary root colors \(A_i(x)\). Let \(d_\pi(x)=\sum_i\pi_i f_i(x)\). Let \(\delta_0,\delta_P\) count, with iid distinct-axis tests (a repeated axis contributes zero), same-root same-color empty and opposite-two squares respectively. Let \(e_0\) be the transverse color-change probability in the endpoint section. Then
\[
   \delta_0-\delta_P+e_0+\sum_i\pi_i^2
       \ \ge\ \frac1r\,\mathbb E_x(2d_\pi(x)-1)^2
       \ \ge\ (2p-1)^2/r .                                                \tag{4}
\]
Consequently the sharp square contribution can often give a stronger quantitative certificate than (1), which additionally produces actual covered faces.

Represent each color at a root by its unit vector \(a_i(x)\in\mathbb R^r\). Let \(u_i(x)=(a_i(x)+a_i(x^i))/2\) and \(\sigma_i=2f_i-1\). The coordinate sum of the vector \(\sum_i\pi_i\sigma_i u_i\) equals \(2d_\pi(x)-1\), so its squared norm is at least the right side of the first inequality pointwise. Its diagonal contribution is at most \(\sum_i\pi_i^2\).

For the off-diagonal contribution fix a geometric \(ij\) square and sample independent uniform corners \(Z,U\). Starting from \(Z\), replace just its \(i\)-bit by the corresponding bit of \(U\) to obtain \(Z_i\), and similarly form \(Z_j\). Conditional on \(Z\), the expected match of \(a_i(Z_i)\) and \(a_j(Z_j)\) equals \(\langle u_i(Z),u_j(Z)\rangle\). Replacing their two colors by \(a_i(U),a_j(U)\) changes the match with probability at most the sum of the two transverse changes. Averaged over roots and ordered axes, each change costs \(e_0/2\). Multiply the match by \(\sigma_i(Z)\sigma_j(Z)\), of absolute value one. At \(U\) the match is independent of \(Z\) conditional on the face; the signed corner average is one on an empty face, minus one on an opposite-two face, and zero on each other square-free pattern. This proves (4).

The coefficient one on the transverse error is sharp in the local comparison. In \(Q_2\), retain just the horizontal side at vertical bit zero. Use color zero on every incidence except the horizontal color at vertex \(00\), which is one. On the pair of distinct axes, the signed face contribution vanishes, the symmetrized off-diagonal Gram entry equals \(1/4\), and the oriented transverse change probability equals \(1/4\). The global factor \(1/r\) in (4) is attained asymptotically on the empty graph with balanced fixed direction classes.

## Positive-density marks and a constraint at minimum vacancy

Let \(p_*\) be the limiting unrestricted maximum edge density. Among sequences with density tending to \(p_*\), let \(v_*\) be the infimum of limiting vacancy, taking convergent subsequences as needed. In the following, the ambient edge-density hypothesis is the possibly weighted one \(p_\pi\to p_*\), with \(\max_i\pi_i\to0\). The \(v_*\) used as a comparison is always the ordinary, unweighted cofinal minimum. Let \(E_{ij}(x)\) be the indicator of an empty \(ij\) square at \(x\), set to zero for \(i=j\).

A stable mark is a bounded direction function \(h_i(x)\) such that both
\(\mathbb E_{x,i,j}|h_i(x)-h_i(x^j)|\) and \(\mathbb E_{x,i}|h_i(x)-h_i(x^i)|\) tend to zero. Here and below axes have law \(\pi\). Additional independently sampled parameters may index the marks, with all expectations taken jointly. For \(0\le h\le1\), put \(\alpha(x)=\sum_i\pi_i h_i(x)\). Then
\[
 \mathbb E[(f_i(x)-p_*)h_i(x)]\longrightarrow0,\qquad
 \liminf\left\{\mathbb E[E_{ij}(x)h_i(x)h_j(x)]-v_*\mathbb E\alpha(x)^2\right\}\ge0.       \tag{5}
\]
In particular **one** stable positive-mass set of marked directions with few empty pairs at the same vertex suffices for sparse-vacancy witnesses on an extremizing sequence. A partition of every direction into classes is unnecessary. If its marked empty mass tends to zero and \(\liminf\mathbb E\alpha^2>0\), one can obtain actual completely covered faces retaining density \(p_*-o(1)\), as shown below.

For fixed \(m\ge2\), cutoff \(\eta>0\), and \(b=1,2\), use the unnormalized weight
\[
             W_b(x,I)=\frac{\prod_{j\in I}h_j(x)}
                             {\max(\alpha(x),\eta)^{m-b}},
\]
where the product includes multiplicity in the ordered tuple. Repeated-axis weights have vanishing expectation. Changing \(x\) to the uniform point in its sampled face changes \(W_b\) by \(o(1)\) in mean for fixed \(m,\eta\). The numerator is a product of bounded factors. Telescoping during the \(m\) independent candidate flips costs at most a fixed multiple of the transverse and own mark changes, and \(\mathbb E|\alpha(x)-\alpha(x^j)|\) is bounded by the transverse change expectation. The cutoff power is Lipschitz on \([0,1]\). This proves the transport even for marks depending on an auxiliary parameter.

The total sampled mass for \(b=1\) differs from \(\mathbb E\alpha\) by at most \(\eta\). Its root retained score differs from \(\mathbb E f_i h_i\) by at most \(\eta\), since only roots with \(\alpha<\eta\) lose any uncut score. After transport the latter is bounded by the unrestricted \(m\)-cube maximum density times the former, up to a vanishing error for fixed parameters. Send first \(n\to\infty\), then \(\eta\to0\), then \(m\to\infty\). This gives \(\limsup\mathbb E[(f_i-p_*)h_i]\le0\). The complementary mark \(1-h_i\) and \(p_\pi\to p_*\) give the matching lower bound.

For \(b=2\), total mass is \(\mathbb E\alpha^2+O(\eta^2)\); mean root edge score is \(\mathbb E\alpha\sum_i\pi_i f_i h_i+O(\eta^2)\). Apply the first assertion to the mark \(\alpha h_i\), which is stable: even its extra own-bit change in \(\alpha\) costs at most the mean transverse change of \(h\). Thus the score is \(p_*\mathbb E\alpha^2+O(\eta^2)+o(1)\). The marked square score before transport differs from \(\mathbb E E_{ij}h_i h_j\) by at most \(\eta^2\), plus vanishing repeated-axis error. Indeed the extra \(m-2\) axes give the factor \((\alpha/\max(\alpha,\eta))^{m-2}\); the uncut conditional score is at most \(\alpha^2\). After transport these are the actual face density and vacancy scores. Choose \(m\to\infty,\eta\downarrow0\) sufficiently slowly. On every subsequence with \(\mathbb E\alpha^2\to\beta>0\) this gives an ensemble of genuine increasing-dimensional faces with normalized mean density tending to \(p_*\). Their densities are individually at most the \(m\)-cube maximum, itself tending to \(p_*\), so their density concentrates at \(p_*\). A normalized mean vacancy below \(v_*\) would then select actual individual near-maximizing faces below \(v_*\), contradicting its definition. Subsequences with \(\beta=0\) give the inequality directly. When the marked empty mass tends to zero and \(\beta>0\), choose the growth even slower so that for each \(m\) the weighted probability of a bad face is \(o(1)\), by the same \(\binom m2 2^{m-2}\) counting argument. Cutoff effects in the *upper* vacancy estimate only decrease the score. After normalization there remain covered faces of density at least \(p_*-o(1)\).

If additionally the weighted ambient vacancy tends to \(v_*\), (5) gives the following statement about **one actual root**, even when the marks depend on that root. For every bounded stable signed mark \(g\),
\[
 \mathbb E[(E_{ij}(x)-v_*)\,g_i(x)]\to0,\qquad
 \liminf\mathbb E[(E_{ij}(x)-v_*)\,g_i(x)g_j(x)]\ge0.                    \tag{6}
\]
Normalize \(|g|\le1\) and apply (5) to \(h_i=(1\pm t g_i)/2\), for fixed \(0<t\le1\). Summing the inequalities cancels the linear terms and uses convergence of the constant term to zero; using both signs and then \(t\downarrow0\) eliminates either sign of the linear correlation. This gives (6) without identifying any spatial independence of the square flags. In particular for any finite palette of actual edge colors of vanishing transverse instability the matrix with entries
\[
  \mathbb E[E_{ij}(x){\bf1}_{C_i(x)=a}{\bf1}_{C_j(x)=b}]
          -v_*\mathbb E[\alpha_a(x)\alpha_b(x)]
\]
has its negative eigenvalues tending to zero and its row sums tending to zero. The trace bounds monochromatic vacancy from below by \(v_*\mathbb E\sum_a\alpha_a^2-o(1)\). The scale-transition example has a stable two-coloring with zero such vacancy, although across every prescribed range of larger face dimensions its independent-position pair tests tend to the constant \(1/8\) law. It fails the same-root conclusion exactly as a sequence with nonminimal positive vacancy can.

The signed comparison was also checked on 102,255 oriented square configurations, including 1,552 nonzero equalities. Another 3,840 rooted weighted tests verify the mass, retained-edge and marked-square identities for both cutoff exponents and fractional marks. The replay compares the normalized score directly with its uncut target in 9,600 exact checks, including 2,437 strictly positive cutoff losses.


### Marks that depend on either endpoint

The conclusions (5) and (6) also hold under the transverse change condition alone, with no requirement on the value of a mark at the other endpoint of its own edge. For \(0\le h_i\le1\), replace it in the selection argument by the edge mark \(u_i(x)=(h_i(x)+h_i(x^i))/2\). Its transverse variation is at most that of \(h\) by averaging. Since \(f_i\) is constant along its own edge, \(\mathbb E f_i u_i=\mathbb E f_i h_i\), and \(\mathbb E u_i=\mathbb E h_i\).

For \(i\ne j\), use the two independent corners \(Z,U\) from (4). The expectation of \(u_i(Z)u_j(Z)\) is the expectation of \(h_i(Z_i)h_j(Z_j)\). Replacing this product by \(h_i(U)h_j(U)\) costs at most the sum of the two transverse changes because the factors are in \([0,1]\). Each replacement costs half of the corresponding mean absolute flip. The estimate remains valid after multiplication by the indicator that the face is empty, which is constant over its four corners. Repeated directions cost at most \(\sum_i\pi_i^2\). Thus both the unmarked second moment and the vacancy-weighted second moment change by \(o(1)\). Formula (6) follows again by applying (5) to \((1\pm tg)/2\).

Consequently the cofinal sparse-vacancy witness condition is equivalent to the existence of a near-maximizing sequence, a diffuse law on its axes, and a transversely stable mark with positive limiting lower second moment and vanishing internal same-root vacancy. One implication uses the completely covered face selection following (5) and edge symmetrization above. For the reverse implication take ordinary uniform axes and the constant mark one on the sparse-vacancy witnesses. This characterization leaves open the existence of the required marks in unrestricted extremizers.

The endpoint extension was tested on all 6,561 ternary-valued pairs of rooted directional marks on a square. Symmetrization changed 5,316 cross moments, each within the stated transverse bound. All 52,488 retained-edge score identities held exactly.
