# The exact local sparse-mass profile at small positive triangle density

Let \(q\in I=[6249/12500,6251/12500]\). For a finite weighted graph of total mass one or a graphon let \(T\) be the unordered triangle mass, \(\beta_q\) the minimum unordered edge mass among fractional \(q\)-sets, and \(D=\int(1/3-d(v))_+\). Use the mean-shortfall constant \(\kappa_0\) of the [explicit global sparse-half theorem](Explicit-global-subthreshold.md). There exists \(T_*>0\) such that, for \(D\le\kappa_0/2\) and \(0<T<T_*\),
\[
                              \beta_q\le {\cal F}_q(T).
\]
The extremal value \({\cal F}_q(T)\) is analytic in \((q,T)\) in a neighborhood of \(I\times\{0\}\). Its unique extremal graphon, up to cut distance zero, consists of a balanced complete five-cycle on mass \(1-b\), a clique on mass \(b\), and constant edge value \(p\) across the two blocks. Both \(b=b(q,T)\) and \(p=p(q,T)\) are analytic. They are specified by the two explicit scalar formulas and the stationary condition below. The extremal graphon has minimum degree above \(1/3\). Finite simple graphs obey a strict upper bound at their measured \(T>0\), and can approximate the extremal graphon with its cost and triangle mass arbitrarily closely. This conclusion gives the asymptotic envelope for ordinary finite sets of cardinality \(\lfloor qn\rfloor\) as well. The argument proves existence of the small-triangle interval; it does not compute its largest endpoint.

Write \(L=q/5-2/25,\ A=4/5-q,\ p_0=1/(5q),\ r=2A,\ K=25q^2A\), and \(d=(-1/5-(1-2p_0)r)/q\). For parameters \(p=p_0+k b\), \(k\) near \(d\), the exact model triangle mass and optimal mass cost are
\[
 \begin{split}
 T_m(b,p)&= b(1-b)^2p^2/5+(1-b)b^2p^2/2+b^3/6,\\
 B_m(b,p)&=L+Ab/5-2b^2/25
                  -\frac{(q p-1/5+b/5)^2}{4(1/2-p)}.             \tag{1}
 \end{split}
\]
Solve \(T_m(b,p_0+kb)=T\) locally for \(b\). Then maximize \(B_m(b,p_0+kb)\) in \(k\) near \(d\); its unique stationary maximum gives \({\cal F}_q(T)\). At a half,
\[
 {\cal F}_{1/2}(T)=
 \frac1{50}+\frac{15}{8}T+\frac{2875}{64}T^2+
 \frac{6209375}{1024}T^3+\frac{31137265625}{24576}T^4+O(T^5).
\]
In particular the cubic lower coefficient from the [second-order theorem](Sharp-second-order-triangles.md) is the sharp upper coefficient on all of \(I\). Higher terms follow from (1), without additional graph reductions.

## The model critical point

For fixed captured exceptional mass \(xb\), the five-cycle base must supply \(q-xb\). For small \(b\) its normalized target lies strictly between \(2/5\) and \(3/5\), uniformly in \(q\) and \(0\le x\le1\). Its exact minimum has two full independent sites and one partial site seeing just one of the two. Indeed transferring between any two partially occupied sites is concave on that line; endpoints with adjacent full sites or a pivot seeing both independent full sites have a strict cost gap. The ten minimal configurations have equal cost. Their unmarked cost is \(a(q-xb)/5-2a^2/25\) with \(a=1-b\). Adding the cross term \(x b(q-xb)p\) and the clique term \(x^2b^2/2\) gives a strictly convex quadratic in \(x\). For \(k\) near \(d\),
\[
 x=x_m=-\frac{qk+1/5}{1-2p}\ \longrightarrow\ r\in(0,1).
\]
Minimization gives (1). The zero marginal condition in physical units is
\[
                       -a/5+p(q-xb)-xbp+xb=0 .                  \tag{2}
\]

The derivative of \(T_m\) in \(b\) at \(b=0\), \(k\) fixed, is \(p_0^2/5>0\). Solve for analytic \(b(T,k)\) by the implicit function theorem. The quotient \((B_m(b(T,k),p_0+kb(T,k))-L-KT)/T^2\) extends analytically to zero because its first two Taylor coefficients before division vanish. Its value at zero is
\[
 C_2(q)-\frac{(125q^2)^2 q^2}{4(1/2-p_0)}(k-d)^2,\qquad
 C_2(q)=(125q^2)^2\left[-2/25+3A/10+2(1-2p_0)A^2\right].
\]
This follows either by expansion of (1), or by evaluating at \(x=r\) in the [stationary-square argument](Sharp-second-order-triangles.md) and subtracting the exact quadratic improvement in \(x\). Its second derivative in \(k\) is strictly negative and uniformly separated from zero. The implicit function theorem applied to its first derivative gives the unique local maximum \(k=k(q,T)=d+O(T)\), uniformly near \(I\), and \(\partial_T{\cal F}_q(T)=K+O(T)\). This construction uses the continuous extension at \(T=0\); all actual optimizers for small positive \(T\) have \(b>0\), \(0<p<1/2\), and \(x_m\) separated from 0 and 1.

## Coarse entry to the neighborhood

It suffices to consider \(\beta_q\ge L+KT+C_2(q)T^2-C T^3\), taking \(C\) sufficiently large uniformly in \(q\); the model analytic lower already exceeds any smaller value. The [physical second-order proof](Sharp-second-order-triangles.md) gives a partition into the marked set \(B\) of mass \(b=125q^2T+O(T^2)\) and the unmarked set with five sites \(U_i\) of masses \(m_i=a/5+O(T^2)\). Write \(F,M\) for the original unordered unmarked extra and missing edge masses relative to those five-cycle sites; \(M_B=b^2/2-E_B\) for the unordered missing clique mass on \(B\); and \(p=\int_{B\times U}W/(ab)=p_0+O(T)\) for the measured cross density. The physical marked rows \(z_i(v)=\int_{U_i}W(v,u)\,du\) stay separated from the five complete-neighbor corners, since their mass outside every best independent pair is greater than \(1/100\) before the small reassignment and removal of \(B\). The estimated cross cut relative to \(p_0\) is \(O(T^2)\), and \(\int_B\sum_i|z_i-p_0/5|=O(T^2)\).

Retaining the strict losses in that proof gives \(F+M+M_B=O(T^3)\). For the unmarked loss the same template wedge charge works uniformly on \(I\): each distinct incompatible extra edge has \(1/5+O(b)\) of eligible common base neighbors, or \(2/5+O(b)\) on a within-site extra edge. The corresponding template mean pair costs tend to \((1+u)/5\) and \((2+u^2)/5\) with \(u=5q-2\); a compatible missing pair costs \(u/5+O(b)\). Missing-edge charges use at most \(0.02M\), since unmarked outside degree is at most \(1/100\). Consequently for any prices \(\sigma=K+o(1)\),
\[
 \text{mean unmarked cost discrepancy}-\sigma T_{UUU}
                           \le -c_1(F+M)                          \tag{3}
\]
for some \(c_1>0\) and all small \(b\). This holds for any marked occupancy bounded between 0 and 1, with the corresponding uniform pivot adjustment; all pair coefficients differ by \(O(b)\). The missing clique loss in the second-order calculation has coefficient tending to \(r^2-Kp_0^2=A(4A-1)>0\). Replacing \(b^2\) in these estimates by \((125q^2T)^2\) costs at most \(O(T^3)\).

There is also the stronger bound \(\int_B\|z-(p_0/5)\mathbf1\|_1^2=O(T^3)\). Around zero deviation, the [marked hinge inequality](Sharp-triangle-supersaturation-mass.md) has a uniform strictly positive linear margin. On the admissible compact marked domain away from zero its margin is strictly positive by the same three-region proof and the exclusion of the five other equality points. Thus the variance correction in the second-order proof can add a small multiple of \(\|z-(p_0/5)\mathbf1\|_1\) to its switching fraction. The resulting saving is a uniformly positive multiple of the claimed square, because the ten-row norm is bounded below there. Its integral remains \(O(T^2)\), so all the earlier correction errors remain \(O(T^3)\). Comparing with the assumed cost proves the square bound.

These estimates suffice to compare the measured \((b,p)\) with a homogeneous model to *coarse* cubic accuracy. Its triangle count is \(T_m=T+O(T^3)\): the one-marked expansion uses the square bound and the zero sum of the total deviations about \(ap/5\), two-marked cross replacements use the known \(O(T^2)\) cut norm times \(b\), and \(T_{UUU}\le F=O(T^3)\). Its clique error is already \(O(T^3)\). For any fixed \(X\in[0,1]\) the ten selectors of unmarked mass \(q-Xb\) have mean cost at most the model cost at that \(X\), plus \(O(T^3)\). The mean base template costs at most its balanced-site value, and the mean site occupancy differs from \((q-Xb)/a\) by \(O(T^2)\) for the cross term of mass \(O(T)\). Errors from the missing clique and unmarked edits are \(O(T^3)\). At \(X=r\) the model cost differs from \(L+KT_m+C_2T_m^2\) by \(O(T^3)\), uniformly for bounded \(k=(p-p_0)/b\) by the stationary-square expansion. The potential improvement over \(r\) in the physical model's quadratic in \(X\) is consequently at most \(O(T^3)\). Since \(1/2-p\) stays bounded below and \(r\) is interior, its minimizer is interior with \(x_m-r=O(\sqrt T)\). It follows that \(k=d+O(\sqrt T)\). Thus (1), the local analytic maximization, and the zero-marginal identity (2) all apply to the *measured* model, even before an exact extremal graphon has been identified.

## Physical selector tests control all cross errors

Now fix \(x=x_m(b,p)\). For each of the ten orientations \(\pi=(i,d')\) with \(d'=\pm1\), use the genuine selector which takes constant marked fraction \(x\), fills sites \(i,i+d'\) and takes the fraction \(f_\pi=(q-xb-m_i-m_{i+d'})/m_{i+2d'}\) of the pivot site \(j=i+2d'\). Let \(C_\pi\) be its true cost, \(\bar C\) their average, and \(S=\bar C-\beta_q\ge0\). Each \(C_\pi\) lies between \(\beta_q\) and \(\beta_q+10S\). Define the two error sizes
\[
 V=\max_i|m_i-a/5|,\qquad
 J=\sup_{Q\subset B,\ A'\subset U}\left|\int_{Q\times A'}(W-p)\right|.
\]
We claim the exact inequality
\[
                         J+V\ \le C(S+F+M+M_B).                   \tag{4}
\]
There is no standalone error power of \(b\) in (4).

For the marginal part let \(A_i=\int_{B\times U_i}W\), \(v_i=m_i-a/5\), \(g_i=A_i-abp/5\); both vectors have sum zero. The fixed cost is, through additive error \(F+M\),
\[
 m_i(q-xb-m_i-m_{i+d'})
    +x(A_i+A_{i+d'}+f_\pi A_{i+2d'})+x^2E_B.
\]
Expand about equal masses, subtract the ten-row mean, and put \(y_i=10x g_i\). At \(b=0,\ q=1/2\) the resulting equations multiplied by 20 have coefficient rows
\[
     -2v_i-4v_{i+d'}+2y_i+2y_{i+d'}+y_{i+2d'}.
\]
At general \(q\in I\) the diagonal \(v_i\) coefficient changes by \(20(q-1/2)\), and the pivot \(y_j\) coefficient by \(2(5q-5/2)\). The remaining errors are at most \(C(b+V)(V+\max|g_i|)\): the pivot fractions differ from the symmetric fraction by \(O(V)\), the symmetric fraction differs from \(u=5q-2\) by \(O(b)\), and \(abp/5=O(b)\). All these errors vanish when the deviations vanish. Each centered fixed cost is \(O(S+F+M)\). The doubled eight-row inverse from the [original selector calculation](Curved-mean-deficit-cut-stability.md) has maximum row norm \(38/5\) on those selected right sides, after imposing both exact zero sums. The \(q\)-perturbation has norm at most \(30/12500\), whose product with \(38/5\) is strictly less than one. For all small \(b\) the remaining deviations are absorbed as well. Thus \(V+\max |g_i|\le C(S+F+M)\).

For the rest of (4), let \(Q\subset B\), \(A'\subset U_j\), and center their indicators by subtracting their relative measures within their respective blocks. Independently add or subtract a small fixed multiple of each centered indicator to the marked or pivot occupancy in any selector containing that pivot. These changes preserve total mass and stay feasible since \(x\) and \(f_\pi\) stay uniformly interior. The base template is unchanged by a zero-mean pivot perturbation, and the complete-clique term is unchanged by a zero-mean marked perturbation. Their actual errors are at most \(C(F+M+M_B)\). The fixed selector is within \(10S\) of the true infimum. Perturbing the marked block alone in both signs thus bounds its centered cross integrals against each of the ten actual base-site forms by \(C(S+F+M+M_B)\). The matrices of those forms tend to the ten rows with pivot coefficient \(u\), whose uniformly bounded left inverse follows from the verified ten-row norm bound. This bounds each centered marked indicator against each whole base site. Perturbing the pivot alone does the same for the centered pivot against \(B\), since \(x\) is bounded away from zero. Perturbing both and choosing the sign of their product bounds their centered mixed cross integral by the same quantity; the two linear terms were already bounded. The constant term on site \(j\) has error \(A_j-bm_jp=O(\max|g_i|+bV)\). Expanding the uncentered indicators and summing the five sites proves (4).

## Comparing triangles at their actual density

For each \(v\in B\) center its neighbor masses at the *measured* value \(z_c=ap/5\), writing \(\delta_i(v)=\mu(N(v)\cap U_i)-z_c\), \(E(\delta)=\sum_i\delta_i\delta_{i+2}\) and \(H=\int_B\|\delta\|_1^2\). The total sum \(\int_B\sum_i\delta_i\) is zero exactly. Each one-marked triangle count differs from the base-template quadratic in its row by at most \(F+M\) per marked vertex. Expanding the quadratic, its linear term integrates to zero. In the two-marked triangle count replace the two cross factors successively by \(p\) while keeping the true factor on \(B\times B\). For fixed other marked vertex the remaining factors are separate nonnegative functions of the two cross coordinates; layer sets give error at most \(J\), integrated over the remaining mass \(b\). For three-marked triangles, each missing internal edge removes at most \(b\) potential third-vertex mass. Thus exactly
\[
 T-T_m=T_{UUU}+\int_BE(\delta)-a p^2 M_B+
                  O\bigl(b(F+M+M_B+J)\bigr).                    \tag{5}
\]
Here and below \(O\) denotes a uniform bound in a sufficiently small neighborhood of the identified model. Every error on the right of (5) is a multiple of a physical discrepancy, so it vanishes at the model itself.

For the fixed selectors the mean template cost is at most \(a(q-xb)/5-2a^2/25\), by averaging the square of neighboring site masses. The mean occupancy on each base site differs from \((q-xb)/a\) by \(O(V)\), so its cross cost differs from the homogeneous value by at most \(CbV\). The marked contribution differs from the clique value by exactly \(-x^2 M_B\). Write \(\Delta_U\) for the mean contribution of the actual unmarked edits. We have
\[
               \bar C-B_m\le\Delta_U-x^2 M_B+CbV.               \tag{6}
\]
By (3), \(\Delta_U-\sigma T_{UUU}\le-c_1(F+M)\) whenever \(\sigma=K+o(1)\).

## Paying neighbor variance while retaining fixed-selector suboptimality

For the limiting hinge define \(\ell_\pi(\delta)=\delta_i+\delta_{i+d'}+u\delta_{i+2d'}\). Its expected switching improvement is \(J_x(\delta)=\mathbb E_\pi[x(\ell_\pi)_++(1-x)(-\ell_\pi)_+]\). On the marked domain there are constants \(\rho,\gamma>0\), uniform on \(I\), such that
\[
 (1+2\rho)[-\sigma E(\delta)]_+ +\gamma\|\delta\|_1^2
                                                  \le J_x(\delta). \tag{7}
\]
Indeed at \(x=r,\sigma=K,z_c=p_0/5\) the full five-coordinate hinge has strictly positive linear margin \(J_r+K E\ge c_3\|\delta\|_1\) after excluding the complete-neighbor corners, by the same central/outer calculation as in the coarse estimate. Also \(J_x\ge c_4\|\delta\|_1\) from the ten-row norm and interior occupancy. On a small ball about zero the latter alone absorbs the quadratic terms. On the compact complement the strict margin persists under \(x-r=o(1),\,\sigma-K=o(1),\,z_c-p_0/5=O(b)\), using continuity and the uniform separation of marked rows from all excluded equality points. Decrease \(\rho,\gamma\) if necessary to obtain (7), also when \(E\ge0\).

Define \(\theta(v)\) to be the left side of (7) divided by \(J_x\), using zero if \(\delta=0\). Then \(0\le\theta\le1,\ \theta\le C\|\delta\|_1\). For each orientation change its marked occupancy by
\[
       \xi(v)=\theta(v)\bigl(\mathbf1[\ell_\pi(\delta)<0]-x\bigr),
       \qquad \Delta=\int_B\xi .
\]
Reduce the unmarked pivot fraction by \(\Delta/m_j\); this is feasible for small \(b\) since \(|\Delta|\le b\). The expected cost saving is \(\int_B\theta J_x\), up to error
\[
             C b(V+J+F+M+H)+C\sqrt{b M_B H}.                    \tag{8}
\]

For clarity, the complete base-template change for site \(i\) is \(-m_i\Delta\). The exact cross change is
\[
 \int_B\xi(z_i+z_{i+d'}+f_\pi z_j)
       -\Delta x A_j/m_j-(\Delta/m_j)\int_B\xi z_j .
\]
The complete-clique change is \(xb\Delta+\Delta^2/2\). In their constant marginal the homogeneous terms sum to zero by (2). Replacing \(m_i\) by \(a/5\) here costs \(O(bV)\); replacing the pivot fraction by the homogeneous \(f_0\) in the constant part also costs \(O(bV)\); the error in \(A_j/m_j-bp\) is bounded by \(J/m_j\). In the \(\delta\)-dependent part \(f_\pi-u=O(b+V)=O(b)\) costs \(O(bH)\) since \(|\xi|\le C\|\delta\|\). Each double-change term is bounded by \(C(\int|\xi|)^2\le CbH\). The change on unmarked discrepancies beyond their fixed cost is at most \(Cb(F+M)\). For the missing marked edges, if \(d_{\rm miss}(v)\) is missing marked degree then \(\int_B d_{\rm miss}^2\le 2b M_B\); Cauchy–Schwarz bounds the linear and quadratic errors on those pairs by \(C\sqrt{bM_BH}\), since \(|\xi|\le1\) and \(\int\xi^2\le CH\). The only remaining first variation is \(\int\xi\ell_\pi(\delta)\), with exact mean \(-\int\theta J_x\). These bounds prove (8) without an error depending on \(b\) alone.

Both the adaptive selectors and the true optimum bound the cost below the fixed-selector mean. In particular \(S\) is at least their expected saving. Retain a fixed positive fraction of \(S\), and use the rest to pay the variance via (7) and (8): choose \(\epsilon>0\) with \((1-\epsilon)(1+2\rho)\ge1\). Combining \(\beta_q=\bar C-S\) with (5)–(8) gives
\[
 \beta_q-B_m-\sigma(T-T_m)\le
   -c_5(F+M+M_B+H+S)+Cb(V+J)                                   \tag{9}
\]
for sufficiently small \(b\). Indeed the marked-hole coefficient is bounded above by \(-x^2+\sigma a p^2\), tending to the strictly negative \(-r^2+A\). The integrated negative part of \(\sigma E(\delta)\) is fully paid, with a fixed additional multiple of \(H\). The terms \(b(F+M+M_B+H)\) and \(\sqrt{bM_BH}\le\sqrt b(M_B+H)/2\) are absorbed in these strict margins. Finally (4) absorbs the entire remaining error in (9). We obtain the uniform local comparison
\[
 \beta_q-B_m-\sigma(T-T_m)\ \le\ -c_6(F+M+M_B+H+S) .            \tag{10}
\]

## Exact conclusion and physical equality

Take \(\sigma=({\cal F}_q(T)-{\cal F}_q(T_m))/(T-T_m)\), using its derivative if \(T=T_m\). Both arguments are positive and small, so \(\sigma=K+O(T)\) as required. The measured \(k\) is in the strictly concave neighborhood already established, and \(B_m\le{\cal F}_q(T_m)\). Formula (10) now gives \(\beta_q\le{\cal F}_q(T)\). The bounds above hold on a uniform neighborhood: otherwise a violating sequence \(q\in I,T\to0\) would enter the same coarse neighborhood, contradicting (10). 

At equality the weighted defect sum in (10) is zero, so the unmarked pairs agree with their complete-cycle template, all marked pairs form a clique, and all the fixed orientation costs coincide with the optimum. By (4), \(V=J=0\), so the unmarked masses are equal and the cross kernel is constant \(p\) almost everywhere. The value \(k\) must be the unique local critical point. Conversely this measured model has exactly \(T,{\cal F}_q(T)\) by (1). For a genuine finite loopless graph a marked set of positive mass has \(M_B>0\), as even its diagonal is missing; hence the finite inequality is strict. Arbitrarily large even simple graphs with complete base pairs, a clique on the other block and quasirandom cross density approximate the explicit model, keeping minimum degree above \(1/3\). Their actual triangle masses converge to the desired mass and their ordinary floor-set costs converge to the graphon optimum by the physical approximation and rounding in the [original sharp theorem](Sharp-triangle-supersaturation-mass.md).

For completeness the same upper and equality conclusions follow for graphons by sampling and compactness if the initial partition theorem is applied only on finite graphs. Sample to cut convergence, controlling triangle mass, fractional optimum and the mean degree shortfall by cut continuity. At the positive shortfall boundary first take a vanishing mixture with the constant-one graphon to create slack. At equality, for fixed sufficiently small positive \(T\), the sampled deficit relative to \({\cal F}_q\) tends to zero. By (10) all physical defects on the right tend to zero. Then (4) gives vanishing cut distance to a measured two-block model; compactness of its two parameters and strict local uniqueness identify its limit. Thus the original graphon has the indicated cut equivalence, independently of the sampling representation.

[Exact rational profile series, stationary correction, and uniform inverse bound](endpoint/verify_exact_clique_cycle_profile.mjs) · [Replay](endpoint/exact-clique-cycle-profile-replay.json).
