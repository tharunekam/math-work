# An original-edge bound for halves in graphs mapping to an odd cycle

Let \(\ell\ge3\) be odd and let \(C_\ell\) denote the simple cycle with vertex set \(\mathbb Z/\ell\) and steps \(\pm1\). If a finite graph \(G\) admits a homomorphism to \(C_\ell\), there is a set of \(\lfloor n/2\rfloor\) vertices spanning at most
\[
                              \frac{e(G)}{2\ell}
\]
edges. The bound uses the edge count of the original graph, allowing arbitrary missing edges between adjacent color classes. Both the constant and its dependence on density are sharp.

Equivalently, give the physical vertices arbitrary probability weights. For \(0\le x_v\le w_v\), \(\sum_v x_v=1/2\), write \(\beta(G)\) for the minimum unordered edge mass \(\sum_{uv\in E}x_ux_v\). With normalized ordered density \(\rho=2\sum_{uv\in E}w_uw_v\), the theorem gives \(\beta(G)\le\rho/(4\ell)\). In particular a graph mapping to \(C_5\) with average degree at most \((1/3+\eta)n\) satisfies
\[
                 \beta(G)\le\frac1{60}+\frac{\eta}{20}.
\]
The value \(1/60\) is attained by a 30-vertex graph regular of degree ten.

## Ten physical halves for five colors, and \(2\ell\) for \(\ell\) colors

Fix a pivot color \(j\). Delete it from \(C_\ell\) and split the remaining even path into its two alternating independent sides \(P_j,Q_j\). Write
\[
       a_j=1/2-w(P_j),\qquad b_j=1/2-w(Q_j).
\]
If either slack is nonpositive, an independent side already has a half. Otherwise \(a_j+b_j=w_j>0\). The pivot has exactly one neighbor in each side.

Take the entire physical side \(P_j\) and the fraction \(a_j/w_j\) of each pivot vertex. This is a true half. Its only internal edges come from the one physical edge class linking \(j\) to its neighbor in \(P_j\), and their contribution is exactly \(a_j/w_j\) times that class's original edge mass. The other side supplies the symmetric template with fraction \(b_j/w_j\). The two reciprocal fractions sum to
\[
         \frac{a_j+b_j}{a_j}+\frac{a_j+b_j}{b_j}
         =4+\frac{(a_j-b_j)^2}{a_jb_j}.
\]

Each target edge \(e\) supplies exactly two templates, one from each endpoint. Let \(r_e\) be their smaller fraction and \(E_e\) its original unordered edge mass. Then \(\beta\le r_e E_e\). The reciprocal \(1/r_e\) dominates the average of the two associated reciprocals. Summing all edges gives the stronger inequality
\[
     \beta(G)\le
       \frac{\rho}{4\ell+\displaystyle\sum_j (a_j-b_j)^2/(a_jb_j)}.
\]
This proves the bound with arbitrary physical edges and capacities. For an unweighted graph, once the best template is chosen, fill its single pivot class with vertices of smallest degree into the chosen side until the required floor half is reached. This takes at most the fractional template's edge count. The pivot vertices form an independent set.

If \(\rho>0\), equality in the universal ratio forces \(a_j=b_j\) for every \(j\). To see that all color masses are then equal, write \(D_j=w(P_j)-w(Q_j)\), taking \(j+1\) as the first element of \(P_j\). The alternating sums give \(D_j+D_{j+1}=w_{j+1}-w_j\). Moreover all \(\ell\) original adjacent color pairs have equal edge mass at equality, because \(\beta\le E_e/2\) for each individual pair at equal color masses.

## The absolute upper bound and its equality cases

Taking the geometric mean of the same \(2\ell\) upper bounds gives
\[
 \beta\le \left(\prod_e E_e\right)^{1/\ell}
       \left(\prod_j \frac{a_jb_j}{w_j^2}\right)^{1/(2\ell)}
 \le \frac12\left(\prod_e E_e\right)^{1/\ell}
 \le \frac12\left(\prod_j w_j\right)^{2/\ell}
 \le \frac{1}{2\ell^2}.
\]
The three inequalities use \(a_j+b_j=w_j\), the physical capacities \(E_{ij}\le w_i w_j\), and \(\sum_j w_j=1\). Equality forces equal color masses and complete joins between every pair of adjacent occupied classes. Conversely the balanced complete blow-up attains the bound for fractional halves. For finite floor halves at equality the common class size must be even. With odd class size \(p\), take the \((\ell-1)/2\) full independent classes and \(\lfloor p/2\rfloor\) vertices in an eligible pivot. This gives \(p\lfloor p/2\rfloor<p^2/2\).

The same product supplies quantitative stability. Put \(x=2\ell^2\beta>0\), \(u_j=1/\ell\), and \(d_{ij}=E_{ij}/(w_iw_j)\). Every color class has positive mass in this case. The preceding inequalities imply
\[
        x^\ell\le \prod_j(\ell w_j)^2\,\prod_e d_e .
\]
Both factors on the right are at most one. Consequently every physical cross-edge density satisfies \(d_e\ge x^\ell\), and
\[
          \|w-u\|_1^2\le -\log x.
\]
For the latter inequality take logarithms of the color-mass product to get \(D(u\Vert w)\le-\log(x)/2\). To check the reverse estimate, group indices with \(w_j>u_j\), of total probabilities \(q,p\) under \(w,u\). Concavity of the logarithm gives \(D(u\Vert w)\ge p\log(p/q)+(1-p)\log((1-p)/(1-q))\). As a function of \(p\) the latter has a minimum at \(q\) and second derivative at least four. It is therefore at least \(2(p-q)^2=\|w-u\|_1^2/2\).

For original density \(\rho>2/\ell\) this also gives a strict bound
\[
                  \beta\le\frac{\exp(-4(\rho-2/\ell))}{2\ell^2}.
\]
Indeed write \(h=w-u\), and let \(A\) be cycle adjacency. Then \(\rho\le w^\mathsf TAw=2/\ell+h^\mathsf T A h\). The supports of the positive and negative parts of \(h\) are each proper subsets of the odd cycle, hence induce bipartite graphs. For any nonnegative vector of total mass \(b\) on a bipartite graph the ordered edge sum is at most \(b^2/2\). Each sign carries mass \(\|h\|_1/2\) and the cross term is nonpositive. This proves \(h^\mathsf T A h\le\|h\|_1^2/4\).

In fact the color masses have a **linear** stability estimate in the absolute relative deficit \(t=1-x\). Put \(z_j=\ell w_j-1\) and \(g_\ell=2-2\cos(\pi/\ell)>0\). Each of the two pivot templates at \(j\) costs at most its slack times the mass of the exposed neighboring color, even when the physical joins are incomplete. Thus
\[
        2(1+z_j)\ \ge\ x\left(\frac{1}{1+z_{j-1}}+
                                      \frac{1}{1+z_{j+1}}\right).
\]
Using \(1/y\ge2-y\) yields \(r=(2I+xA)z+2t\mathbf1\ge0\), with \(\sum_j r_j=2\ell t\). It follows that \(\|r-2t\mathbf1\|_2\le2t\sqrt{\ell(\ell-1)}\). The eigenvalues of \(A\) are \(2\cos(2\pi j/\ell)\), by substitution of the discrete Fourier characters. The smallest eigenvalue of \(2I+xA\) is at least \(g_\ell\) since \(\ell\) is odd. Therefore
\[
 \|w-u\|_2\le \frac{2}{g_\ell}\sqrt{\frac{\ell-1}{\ell}}\,t,
 \qquad
 \frac{2x}{\ell}\le \rho \le \frac2\ell+\frac{\ell-1}{g_\ell^2}\,t^2 .
\]
The left density inequality is the original-edge theorem. The right follows from the preceding bipartite-sign estimate and Cauchy–Schwarz. In particular the original edge density cannot rise above that of the balanced blow-up by more than a quadratic function of the relative half deficit.

## Sharpness for every limiting density up to \(2/\ell\)

A balanced complete odd-cycle blow-up has \(\rho=2/\ell\). On the scale of one unit per color its required half is \((\ell-1)/2+1/2\). A two-coordinate fixed-total transfer makes the unordered energy concave in the transfer, so some minimum has \((\ell-1)/2\) full classes and a single half class. If any two full classes are adjacent they cost at least one. Otherwise the full classes form a maximum independent set of the odd cycle and the half class sees at least one of them, costing at least \(1/2\). A template attains \(1/2\). Thus \(\beta=1/(2\ell^2)=\rho/(4\ell)\). Ordinary finite equality holds when each color has the same even number of vertices.

More generally take such blow-ups of orders \(n\) tending to infinity and retain each edge independently with probability \(p\). For any fixed half, the expected number of its edges is at least \(pn^2/(2\ell^2)\). An additive \(2n^{3/2}\) lower-tail deviation has probability exponentially small enough to sum over all \(2^n\) subsets, by Hoeffding's inequality. The total edge count likewise differs from \(pn^2/\ell\) by at most \(2n^{3/2}\) with probability tending to one. Some sequence therefore has \(\rho\to 2p/\ell\) and \(\beta\to p/(2\ell^2)\). This proves that for **every** limiting original density \(0\le\rho\le2/\ell\), the sharp asymptotic maximum is \(\rho/(4\ell)\). Uniform capacities and even order ensure that the minimum of the fractional half problem is an ordinary half minimum by the same two-coordinate transfer.

## A finite sharp example at average degree one third

Take the categorical graph product \(C_5\times K_6\). Its vertices are pairs \((i,t)\) with \(i\) a cycle color and \(t\) one of six labels. Two are adjacent exactly when their colors are neighbors and their labels differ. Each vertex has ten neighbors, so the graph has 30 vertices and 150 edges.

For a fifteen-vertex half let \(h_i\) be the number selected in color \(i\). Between consecutive colors its edge count is \(h_i h_{i+1}\) minus the number of shared selected labels. That intersection has size at most \(\min(h_i,h_{i+1})\). Simultaneous equality across the cycle is attained by taking the initial \(h_i\) labels in each color. Thus the exact minimum is
\[
 \min_{\substack{0\le h_i\le6,\ h_i\in\mathbb Z\\
                  \sum_i h_i=15}}
       \sum_i\bigl(h_i h_{i+1}-\min(h_i,h_{i+1})\bigr)=15 .
\]
There are 1,451 occupancy profiles, of which ten attain fifteen. A representative profile is \((0,3,6,0,6)\). The verifier checks each formula directly against the 150 physical edges. Uniform blow-ups preserve this normalized optimum. Hence the \(1/60\) conclusion at density \(1/3\) is sharp even among regular finite graphs. [Exact arithmetic and original graph verifier](verify_odd_cycle_original_density.py) · [Replay receipt](odd-cycle-density.json)
