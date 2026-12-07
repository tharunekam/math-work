# Cut-distance stability at the full second-order deficit scale

Consider the sharp mean-degree profile of [the sparse-half deficit theorem](Mean-degree-deficit-second-order.md). Fix \(\lambda,e\) in its curved regime and suppose \(0<t<1/25\), where \(t=\min\{1/25,e,(e-\lambda-3/5)/2\}\). Use its notation \(K_0=15/8,\ b_0=125T/4,\ L=1/50\), and set
\[
 R=T^3+\big[L+K_0T+b_0^2 H(\lambda,e)-\beta\big]_+,\qquad
 b_{\rm mod}=b_0+(5/2+5t)b_0^2,\qquad
 p_{\rm mod}=2/5-(3/5+t)b_0 .
\]
Assume the normalized mean deficit at the floor \(2/5+\lambda b_0^2\) is at most \(e b_0^2\), and \(R=o(T^2)\). After relabeling, the original graph in cut norm is within \(O_{\lambda,e}(R)\) of a clique of mass \(b_{\rm mod}\), a balanced complete five-cycle on its complement, and constant cross density \(p_{\rm mod}\) between them. The same holds for measurable weighted kernels under the finite approximation in the [physical second-order theorem](Sharp-second-order-triangles.md). Cut distance allows splitting weighted vertices into measurable twins. The order estimates below apply to actual pair integrals. In particular the resulting original cross cut error is \(O(T^3)\) for sequences attaining the published quadratic bound to within \(O(T^3)\).

The conditions \(0<t<1/25\) give strict positive prices and selector curvature in the places where they are needed. The constants may depend on \(t\); the statement does not assert uniform rates at the endpoints of the curved regime.

## Keeping the losses in the two-price inequality

Take the physical partition from the [degree theorem](Minimum-degree-second-order.md) and write \(B\) for its marked set, \(b=\mu(B)=b_0+O(T^2)\), \(a=1-b\), \(U=\bigcup U_i\) for the other vertices. With unordered induced internal mass \(E_B\), cross density \(\bar p\), and unmarked extra/missing masses \(F,M\), put
\[
 s=2E_B/b^2,\quad k=(\bar p-2/5)/b,\quad z=(F-M)/b^2,\quad c=1/2+5t/2.
\]
The optimizing prices are \(P=h,\ U'=0\) or \(P=U'=h/2\), according to the sign test of the degree-deficit theorem, with \(h=1/20-5t/4>0\). The fixed starting occupancy is \(c\). The coefficient of \(s\) in its upper bound is \((c^2-3/10+2P)/2>0\). The original unmarked wedge upper is at most \(-3F/40-M/16+O(T^3)\); only \(-2U'(F-M)\) was retained, where \(2U'\le1/20\). Consequently
\[
                  b^2(1-s)+F+M=O(R).                              \tag{1}
\]
The degree surplus inequalities used by these positive prices must also be tight within \(O(R)\). More explicitly, with \(l_B=k+s-2/5+O(b)\), \(l_U=k+2z+O(b)\), in the first case \(b^2 l_B=-e b^2+O(R)\) (here \(t=e\)); in the second \(b^2(l_B+l_U)=(\lambda-e)b^2+O(R)\) (here \(2t=e-\lambda-3/5\)). Combined with (1), either identity gives
\[
                       k=-(3/5+t)+O(R/b^2).                        \tag{2}
\]
At a tie either positive-price choice with its indicated identities gives this same value.

We will need the actual fixed \(c\)-selectors to be near optimal *before* applying their adaptive variance correction. For each \(v\in B\) let \(\delta_i=\mu(N(v)\cap U_i)-2/25\). The tilted hinge \(J_c+K_0 E(\delta)\) from the degree theorem dominates a positive constant times \(\|\delta\|_1\) on the marked domain. To see this quantitatively, the central box proof subtracts strictly less than its ten-row codimension bound per unit displacement. The complete-neighbor corners stay a fixed distance from marked profiles, because marked vertices have outside mass greater than \(1/100\) relative to a best pair, up to the small mass reassigned at the original partition; removing marked neighbors changes this by at most \(b\). On those boxes the linear margin is strictly positive. Every other verified dyadic box has positive gap. Interpolate the endpoint proofs for the tilt as in (4) of the degree theorem. Thus \(J_c\ge c_1\|\delta\|_1\), \(J_c\le c_2\|\delta\|_1\), and when \(E(\delta)<0\) its canceling fraction \(\theta=[-K_0 E(\delta)]_+/J_c\) is bounded away from one. Increasing \(\theta\) by a sufficiently small constant times \(\|\delta\|_1\) therefore preserves \(0\le\theta\le1\), including when \(E(\delta)\ge0\). Its integral remains \(O(b^2)\), so all original pivot-adjustment errors are \(O(b^3)\). The additional saving is a positive multiple of \(\int_B\|\delta\|_1^2\). Keeping that loss in the optimal dual bound proves
\[
                             \int_B\|\delta\|_1^2=O(R).             \tag{3}
\]
It follows that the variance in the fixed-occupancy triangle calculation itself is \(O(R)\). Equivalently the original correction at \(\theta\) would save only \(O(R)\). Each of the ten initial fixed-\(c\) selectors has true cost between \(\beta\) and \(\beta+O(R)\): their average has this upper bound, and each individual is feasible with probability \(1/10\).

## The five class masses and all five cross marginals

Denote \(m_i=\mu(U_i)\), \(A_i=\int_{B\times U_i}W\), \(Z=\sum_i A_i\). The [uniform first estimates](Sharp-second-order-triangles.md) give \(m_i=a/5+O(b^2)\) and \(A_i=Z/5+O(b^2)\). Define \(v_i=m_i-a/5,\ g_i=A_i-Z/5\), so both vectors have zero sum. In a fixed-\(c\) selector for indices \(i,d=\pm1\), both \(U_i,U_{i+d}\) are full and the fraction of \(U_{i+2d}\) is
\[
 f_\pi=\frac{1/2-cb-m_i-m_{i+d}}{m_{i+2d}}=f_0+O(b^2),\qquad
 f_0=\frac{1/2-cb-2a/5}{a/5}=1/2+O(b).
\]
Its unmarked template cost is \(m_i(1/2-cb-m_i-m_{i+d})\). Its cross cost is \(c(A_i+A_{i+d}+f_\pi A_{i+2d})\) and its marked cost is \(c^2E_B\). All unmarked edit costs are \(O(R)\) by (1). Expanding about equal masses, then subtracting the mean over the ten nearly equal costs, gives
\[
           -v_i/10-v_{i+d}/5+c(g_i+g_{i+d}+g_{i+2d}/2)=O(R).     \tag{4}
\]
Errors from \(f_\pi-f_0\), from replacing \(f_0\) by \(1/2\) on the zero-sum marginal deviations, and from using the limiting linear coefficients of the template are all \(O(b^3)\). The linear terms in (4) have zero mean in each orientation.

There is no hidden null direction in (4). For \(y_i=10c\,g_i\) the two cyclic symbols are \(A(z)=-1-2z,\ B(z)=1+z+z^2/2\), and the reverse orientation uses \(z^{-1}\). On the fifth roots of unity,
\[
            2[A(z)B(z^{-1})-A(z^{-1})B(z)]=z^2-z^3.
\]
This is nonzero on each of the four nonconstant modes. The two zero means fix the constant mode. Hence \(\max_i(|v_i|+|g_i|)=O(R)\). The [rational replay](endpoint/verify_curved_cut_stability.mjs) adds the two exact zero-sum rows to eight doubled selector equations; the explicit integer matrix has determinant 80, and its inverse has row absolute sum at most \(38/5\) on those eight nonzero right sides. Thus orientational errors cannot cancel a class imbalance with an oppositely signed cross imbalance at this order.

## Every physical cross cut

Take arbitrary \(Q\subset B\) and \(S\subset U_j\). Let \(F_Q=\mathbf1_Q-\mu(Q)/b\), \(G_S=\mathbf1_S-\mu(S)/m_j\) on their respective blocks. A sufficiently small *fixed* multiple of \(F_Q\) can be added with either sign to the constant marked occupancy \(c\), and a sufficiently small fixed multiple of \(G_S\) with either sign to the pivot occupancy \(f_\pi\). Both retain the correct total mass independently. The uniform lower and upper slack of \(c\) and \(f_\pi\) ensures feasibility.

The complete-clique marked contribution is unchanged by either signed mean-zero marked perturbation. Its true change differs from this by \(O(R)\) because the missing internal mass is \(O(R)\). On the complete-cycle template pivot class the corresponding statement holds since it has no internal edges and every other site sees its total selected mass. The actual change there is \(O(R)\) by the unmarked edit bound. The original ten costs are already \(\beta+O(R)\). Therefore, varying only the marked occupancy in the two signs,
\[
 \int_B F_Q\left(z_i+z_{i+d}+f_\pi z_{i+2d}\right)=O(R),
 \qquad z_i(v)=\mu(N(v)\cap U_i).
\]
The ten forms \(z_i+z_{i+d}+z_{i+2d}/2\) have full column rank by the established norm bound. Their \(O(b)\) perturbation at the actual \(f_\pi\) still has a uniformly bounded left inverse. Thus \(\int_{B\times U_j} F_Q W=O(R)\) separately for every \(j\). Varying only the unmarked pivot similarly gives \(\int_{B\times U_j} G_S W=O(R)\), since the entire marked occupancy was the common positive \(c\). With both perturbations present the linear terms already cost \(O(R)\), and choosing the two signs of their product then gives \(\int_{B\times U_j}F_Q G_S W=O(R)\). These arguments hold for arbitrary physical subsets, with uniform implied constants.

Expand \(\mathbf1_Q\mathbf1_S\) in its two centered indicators and their means. The constant term is correct within \(O(R)\) by \(A_j=Z/5+O(R)=b m_j\bar p+O(R)\), already proved in (4). It follows that
\[
              \sup_{Q\subset B,\ S\subset U}
              \left|\int_{Q\times S}(W-\bar p)\right|=O(R).
\]
This proves the cross assertion for the full adjacency kernel, including within each individual site. Together with (1), the class masses from (4) and (2), it gives cut distance \(O(R)\) to an equal-five-site graph with exceptional mass \(b\) and cross density \(2/5-(3/5+t)b\).

## Recovering the exceptional mass from the observed triangle count

One can now count triangles in that explicit block model to error \(O(R)\). For completeness the triangle difference between two bounded graphons on the same space is \(O(\|W-W'\|_\square)\) by telescoping the three edges, fixing their common third coordinate for each difference, and integrating the two other bounded factors by layer sets. The small class mass changes are admissible edits of mass \(O(R)\). Alternatively use (3) directly in the one-marked triangle formula and (1) in the zero- and two-marked formulas. Put \(p=2/5-(3/5+t)b\). The model yields
\[
 T=\frac{b(1-b)^2 p^2}{5}+\frac{(1-b)b^2p^2}{2}+\frac{b^3}{6}+O(R)
   =\frac4{125}b-\left(\frac2{25}+\frac{4t}{25}\right)b^2+O(R).
\]
Consequently \(b=b_0+(5/2+5t)b_0^2+O(R)\). Replacing \(b\) by this mass in the block partition changes cut distance by \(O(R)\); using \(b_0\) in the linear cross-density term costs only \(O(b^3)\) in total cross mass. This proves the stated model using only the observed \(T\) and the prescribed deficit parameters. The model's two block degrees therefore also approximate the original degree function in weighted \(L^1\) to \(O(R)\) after the same relabeling, since integrating a cut discrepancy over one coordinate bounds the \(L^1\) signed row-sum discrepancy by twice its cut norm.

[Exact cyclic symbol, rational inverse and triangle-mass conversion](endpoint/verify_curved_cut_stability.mjs) · [Replay](endpoint/curved-cut-stability-replay.json).
