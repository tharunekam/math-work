# The sharp second-order triangle coefficient near a sparse half

Use unordered triangle mass \(T\), mean degree shortfall \(D=\sum w_v(1/3-d(v))_+\), the true fractional minimum \(\beta_q\), and \(L(q)=(5q-2)/25\) on \(I=[6249/12500,6251/12500]\). Set
\[
 A=4/5-q,\qquad p_0=1/(5q),\qquad r=2A,\qquad K=25q^2A,
 \qquad
 C_2(q)=(125q^2)^2\left[-\frac{2}{25}+\frac{3A}{10}
                                      +2(1-2p_0)A^2\right].
\]

**Theorem.** Uniformly for \(q\in I\) over weighted finite graphs with \(D\le\kappa_0/2\), \(\kappa_0=10^{-10^{10^{133}}}\), as \(T\downarrow0\),
\[
                  \beta_q\le L(q)+K(q)T+C_2(q)T^2+O(T^3).
\]
The cubic error is optimal in order: at each \(q\) the lower examples below have a strictly positive cubic term after subtraction of the sharp quadratic term. For each \(q\), even-order finite graphs with \(\delta>n/3\) attain \(L(q)+K(q)T+C_2(q)T^2+O(T^3)\) along a sequence. Thus \(C_2(q)\) is the exact supremal second-order coefficient, also for the optimal ordinary \(\lfloor qn\rfloor\)-vertex cost. In particular the coefficient at a half is \(2875/64\), following the leading \(15/8\). The constants implicit in the upper error are absolute; an explicit but nonsharp coefficient of \(T^2\) for all small \(T\) is in the [finite quadratic-remainder theorem](Quadratic-triangle-remainder.md).

There is a second-order stability statement on the exceptional vertices. If \(\beta_q=L(q)+K(q)T+(C_2(q)+o(1))T^2\), the exceptional block of mass \((125q^2+o(1))T\) in the physical partition below has induced ordered edge density \(1-o(1)\) relative to its own mass squared. At first order this internal edge density was unconstrained.

## Quantitative consequences of the marked-vertex inequality

For the stated unrestricted upper bound we may assume \(\beta_q\ge L+KT\), since \(C_2(q)>0\) uniformly on \(I\). The estimates in this section also hold if \(\beta_q\ge L+KT-C_0T^2\) for any fixed \(C_0\), with constants depending on \(C_0\): every use of the half lower bound below has an \(O(T^2)\) allowance. This version permits comparison of second-order coefficients of either sign. Take the partition in the [finite remainder proof](Quadratic-triangle-remainder.md) and denote its five unmarked classes by \(U_j\), their union by \(U\), and the marked set of final outside degree above \(1/100\) by \(B\), of mass \(b=O(T)\). For unordered pairs in \(U\) write \(M_U,F_U\) for missing template and extra masses. Write \(T_{UUU}\) for the unordered triangle mass in \(U\). All constants below are uniform for \(q\in I\).

Two nonnegative losses, dropped when proving the previous upper bound, give
\[
 M_U+F_U+T_{UUU}=O(T^2),\qquad
 \int_B\sum_j|z_j(v)-p_0/5|\,d\mu(v)=O(T^2).                 \tag{1}
\]
Here \(z_j(v)\) are the actual neighbour masses to the whole five-class partition. For the first estimate the original unmarked bound was \(\ell T_{UUU}+(0.02\ell-u/5+2h)M_U\), where \(u=5q-2\), \(\ell<1.51,\ K>1.87\), \(h=320000T\). The two strictly positive margins against \(K T_{UUU}\) and zero are bounded away from zero. All other errors in the preceding proof are \(O(T^2)\), so \(M_U+T_{UUU}=O(T^2)\). Each low-low extra edge has at least \(0.19\) of unmarked common template neighbours. Its actual triangle or missing-edge charge gives \(0.19 F_U\le T_{UUU}+0.02M_U\).

For the second estimate keep the exact nonnegative [hinge gap](Sharp-triangle-supersaturation-mass.md) in the cost of each marked vertex, evaluated at \(y_j=5\min(z_j,1/5)\). Its physical normalization is \(G_u(y)/250\). In the box about \(p_0\mathbf1\) the verified bound is a positive constant times \(\sum |y_j-p_0|\), uniformly on the parameter interval. The five complete-neighbour boxes have a positive linear bound from their respective complete-neighbour vectors, and the complement of all six boxes has a fixed positive gap. The physical vectors here stay separated from every complete-neighbour vector: all marked vertices had been reassigned to a best independent pair in the preliminary partition, and the total reassigned mass was below \(0.000028\). The mass outside any best pair in the final partition is therefore at least \(1/100-2(0.000028)\). Clipping changes each coordinate by at most \(24000T\). Thus on the marked domain the hinge gap bounds a fixed positive constant times distance to \(p_0\mathbf1\). Integrating the retained loss proves (1), since the error from clipping is \(O(bT)\).

Replacing \(z_j\) in (1) by \(z_j^U(v)=\mu(N(v)\cap U_j)\) costs at most \(b^2\). For fixed \(v\), the triangle mass with its other two vertices in \(U\) differs from \(E(z^U)=\sum_j z_j^U z_{j+2}^U\) by at most \(M_U+F_U\). We obtain 
\[
       T=b p_0^2/5+O(T^2),\qquad b=125q^2T+O(T^2),            \tag{2}
\]
since triangles with at least two marked vertices have mass at most \(b^2/2\).

Put \(a=1-b\), \(c_i=\mu(U_i)\). Each of the ten selectors which occupies no marked vertex, fills \(U_i,U_{i+d}\) for \(d=\pm1\), and interpolates on \(U_{i+2d}\) to mass \(q\), has template cost \(c_i(q-c_i-c_{i+d})\). Its actual cost differs by at most \(M_U+F_U=O(T^2)\). Their mean template cost is at most \(a^2L(q/a)=L+Ab/5-2b^2/25=L+KT+O(T^2)\) by (2). Since every true cost is at least \(L+KT\), every individual cost is within \(O(T^2)\) of that number. Subtract the two orientations out of \(i\) and use \(c_i>0.19\). The comparisons \(c_{i+1}-c_{i-1}=O(T^2)\) connect all labels. Therefore
\[
                              c_i=a/5+O(T^2).                   \tag{3}
\]

We also need the actual cross adjacency \(W\) on \(B\times U\), rather than just its five marginals:
\[
          \sup_{Q\subseteq B,\ S\subseteq U}
               \left|\int_{Q\times S}(W-p_0)\right|=O(T^2).    \tag{4}
\]
Fix \(Q\subseteq B\), occupy it entirely and reduce the previous unmarked pivot to give mass \(q\). All the resulting costs are \(L+KT+O(T^2)\). Indeed the unmarked template loses \(c_i\mu(Q)\); the cross part gains \(\mu(Q)/5+O(T^2)\) by (1), (3), since the new pivot coefficient is \(u+O(T)\) and \(qp_0=1/5\). The edges within \(Q\) and unmarked discrepancies only cost \(O(T^2)\). On each pivot class \(P=U_j\) one can perturb its inclusion fraction by either sign of \((\mathbf1_S-\mu(S)/\mu(P))/10\), for \(S\subseteq P\). Both signs remain feasible. The unmarked template sees zero change, as the perturbation has mean zero there and \(P\) is independent in that template. Unmarked discrepancies again change by only \(O(T^2)\). As neither alternative can have cost below \(\beta_q\), the cross integral against this mean-zero perturbation is \(O(T^2)\). The integral on \(Q\times P\) is \(p_0\mu(Q)\mu(P)+O(T^2)\) by (1), (3). Summing the five class estimates gives (4).

## The second-order physical selector

We use the entire marked set \(B\). Write \(Z=\int_{B\times U}W=ba\,\bar p\), and \(E_B\) for its internal unordered edge mass. Thus \(\bar p=p_0+O(T)\) by (1). Start by selecting the **constant fraction \(r=2A\)** of each marked vertex. On \(U\) use the ten physical template selectors at total unmarked mass \(q-rb\). Their mean template cost is at most \(a(q-rb)/5-2a^2/25\). Their mean occupancy at each class is \((q-rb)/a+O(T^2)\): compare their pivot fractions to the values at five equal capacities \(a/5\), using (3) and denominators greater than \(0.19\). Hence the expected physical cross cost is \(r(q-rb)b\bar p+O(T^3)\), and the internal marked cost is \(r^2E_B\). Their unmarked discrepancy contributes at most \(KT_{UUU}\); the same wedge bound as in (1) holds with coefficients \(1+u+O(T)\) and \(-u/5+0.02(1+u)+O(T)\), with strict margins.

We now correct the marked occupancies just enough to pay for the variance of their neighbour rows. Write \(z=z^U(v)\) and \(z_c=p_0/5\). Each coordinate is in \([0,1/5]\) for small \(T>0\), because \(z_j\le c_j=(1-b)/5+O(T^2)<1/5\) by (2), (3). Let \(\delta=z-z_c\mathbf1\), \(\ell_\pi(\delta)=\delta_i+\delta_{i+d}+u\delta_{i+2d}\). Then \(z_i+z_{i+d}+u z_{i+2d}=1/5+\ell_\pi(\delta)\). Under a nominal marginal cost \(1/5\), the improvement on switching a marked occupancy \(x\) to \(\mathbf1[\ell_\pi(\delta)<0]\), averaged over the ten choices, is
\[
   J_x(\delta)=\mathbb E_\pi\{x(\ell_\pi(\delta))_+
                               +(1-x)(-\ell_\pi(\delta))_+\}.
\]
For \(x=r\), \(J_r(\delta)\ge c'\|\delta\|_1\) for an absolute \(c'>0\), by the [verified ten-row norm bound](Sharp-triangle-supersaturation-mass.md) and the separation of \(r\) from 0 and 1. More importantly, the *global* hinge inequality on the whole five-coordinate box says exactly
\[
                         J_r(\delta)+K E(\delta)\ \ge0.          \tag{5}
\]
Indeed its fixed-occupancy alternative has value \(A/5+r(q\sum_j z_j-1/5)\). On subtracting \(K E(z)\), the constant and linear parts vanish since \(q p_0=1/5,\ Kp_0^2=A,\ rq=2Kz_c\). The remaining difference is \(-KE(\delta)\). Passing from fixed to adaptive occupancy saves \(J_r(\delta)\).

When \(J_r>0\) set \(\theta(v)=[-K E(\delta)]_+/J_r(\delta)\), taking \(\theta=0\) if \(J_r=0\). Relation (5) gives \(0\le\theta\le1\); the norm bound and \(|E(\delta)|\le\|\delta\|_1^2\) give \(\theta\le C\|\delta\|_1\). Thus \(\int_B\theta=O(T^2)\) by (1). Replace \(r\) by
\[
               r+\theta(v)(\mathbf1[\ell_\pi(\delta)<0]-r)
\]
at every marked vertex, and correct the unmarked pivot uniformly to restore mass exactly. Its fraction changes by only \(O(T^2)\), well within either endpoint. The mean cost change relative to the preceding fixed selectors is
\[
                  -\int_B\theta(v)J_r(\delta)\,d\mu(v)+O(T^3).
\]
To check the remainder, the actual initial pivot coefficient differs from \(u\) by \(O(T)\), and its marginal unmarked template cost differs from \(1/5\) by \(O(T)\). Both errors multiply at most \(\int_B\theta\). Interactions with another marked vertex, including those of the changed pivot with the original marked selection, cost \(O(b\int_B\theta)\). The change on unmarked discrepancies is \(O((M_U+F_U)\int_B\theta)\). These estimates are uniform over all ten selectors.

Write \(T_{BUU}\) and \(T_{BBU}\) for triangles with one and two marked vertices. Every marked vertex's true unmarked neighbour edges differ by at most \(M_U+F_U\) from \(E(z)\). The quadratic expansion about \(z_c\mathbf1\) gives
\[
  T_{BUU}
   = b a^2\bar p^2/5+\int_B E(\delta)\,d\mu(v)+O(T^3).
\]
Here the correction of the squared mean is \(5b(a\bar p/5-z_c)^2=O(T^3)\). The negative part of the displayed integral is paid in full by the occupancy correction. For \(T_{BBU}\) replace each of the cross factors \(W(x,z),W(y,z)\) by \(p_0\), with \(x,y\in B,z\in U\), retaining the actual inner edge \(W(x,y)\). When the other marked coordinate is fixed, its two other factors are separate nonnegative functions of the remaining variables, so (4) bounds the replacement by \(O(T^2)\) using level sets. Integrating the fixed coordinate costs \(b=O(T)\). Since each unordered marked pair was counted twice,
\[
                         T_{BBU}=p_0^2a E_B+O(T^3)
                                =p_0^2 E_B+O(T^3).
\]
The three sets of triangles \(UUU,BUU,BBU\) are disjoint and any triples entirely in \(B\) have nonnegative cost.

After subtracting \(L+KT\), expand the resulting upper bound as
\[
 \begin{aligned}
 &b\big[(A-r)/5+rq\bar p-K\bar p^2/5\big]\\
 {}+{}&b^2\big[-2/25+r/5-r^2p_0+2Kp_0^2/5\big]
       +(r^2-Kp_0^2)E_B +O(T^3).
 \end{aligned}
\]
The first bracket equals \(-K(\bar p-p_0)^2/5\), which is nonpositive. Also \(Kp_0^2=A\) and \(r^2-A=A(4A-1)>0\) uniformly. Thus \(E_B\le b^2/2\) gives the stated coefficient after substituting \(b^2=(125q^2)^2T^2+O(T^3)\). Attainment up to \(o(T^2)\) forces \(b^2/2-E_B=o(T^2)\), proving the density assertion. In fact the same bound retains the loss \((r^2-A)(b^2/2-E_B)\) on its right-hand side.

## Matching finite examples

Take a balanced complete five-cycle base of total mass \(1-t\), an exceptional **clique** of mass \(t\), and constant cross-edge probability \(p_t=p_0+d t\), where
\[
                        qd=-1/5-(1-2p_0)r .
\]
When the selected exceptional mass is \(h\in[0,t]\), optimize the remaining mass on the balanced base. For all small \(t\), uniformly for \(q\in I\), the normalized base mass lies in \([2/5,3/5]\). The exact minimum in this block graphon is
\[
 L(q)+At/5-2t^2/25+
      (q p_t-1/5+t/5)h+(1/2-p_t)h^2 .
\]
The minimizing exceptional mass is \(h=t r(1-2p_0)/(1-2p_t)=rt+O(t^2)\), strictly inside the interval. The unordered triangle density is
\[
           T=t(1-t)^2p_t^2/5+(1-t)t^2p_t^2/2+t^3/6.
\]
Expansion gives \(\beta_q-L-KT=(C_2(q)/(125q^2)^2)t^2+O(t^3)=C_2(q)T^2+O(T^3)\). The same construction gives an explicit obstruction at the next order. Its second-order exceptional mass coefficient is \(B_2=-2/25-(1/2-p_0)r^2\) and its third-order coefficient is \(B_3=-r^2d\), by expanding the minimum of the displayed one-variable quadratic. Write \(T=t_1t+t_2t^2+t_3t^3+O(t^4)\), where
\[
 t_1=p_0^2/5,\quad
 t_2=2p_0(d-p_0)/5+p_0^2/2,\quad
 t_3=(d^2-4p_0d+p_0^2)/5+p_0d-p_0^2/2+1/6 .
\]
Its exact coefficient of \(T^3\) beyond \(L+KT+C_2T^2\) is the lower bound
\[
 C_{3,\mathrm{clique}}(q)=(B_3-Kt_3-2C_2t_1t_2)/t_1^3 .
\]
At \(q=1/2\) this is \(6209375/1024\). The accompanying verifier expands the degree-nine polynomial in \(q\) exactly, translates it to powers of \(q-1/2\), and bounds every nonconstant term at radius \(1/12500\); it gives \(C_{3,\mathrm{clique}}>6062\) on \(I\). This shows the optimal error order without requiring a globally sharp cubic coefficient.

The five base degrees tend to \(2/5\) and the exceptional degree tends to \(p_0>1/3\). Approximate this six-block graphon by arbitrarily large even-order finite graphs with complete base pairs, a clique on the exceptional vertices and independent Bernoulli cross edges. Concentration of every degree and of the normalized cut discrepancy permits errors \(o(t^4)\) in half cost, triangle density, and floor rounding, while retaining the strict minimum degree. The [finite approximation argument](Sharp-triangle-supersaturation-mass.md) works uniformly in the prescribed mass.

The upper statement also applies to graphons with the same unordered normalization and mean shortfall. For each member of a sequence with \(T\downarrow0\), approximate by a sufficiently large ordinary sample at cut error \(o(T^4)\), choosing its shortfall within any prescribed tolerance by cut continuity. At the boundary \(D=\kappa_0/2>0\) first mix the graphon with the constant-one kernel in a proportion \(o(T^4)\) to give strict shortfall slack. Triangle mass and the fractional-set minimum change by \(o(T^3)\), uniformly in \(q\); the latter follows by integrating the two selector level sets in the cut norm and taking a common pullback. Thus finite approximations establish the same asymptotic upper and the same sharp coefficient for graphons.

[Laurent-polynomial replay of the physical optimization and its attaining model](endpoint/verify_sharp_second_order.mjs) · [Output](endpoint/sharp-second-order-replay.json).
