# Sharp triangle supersaturation throughout the sparse-set mass interval

Let \(I=[6249/12500,6251/12500]\), \(T=\#K_3(G)/n^3\), and \(D=n^{-2}\sum_v(n/3-d(v))_+\). Write \(\beta_q\) for the minimum unordered edge mass of a fractional \(q\)-set and put
\[
 L(q)=q/5-2/25,\qquad K(q)=25q^2(4/5-q).
\]
There is an absolute \(\kappa_0>0\) such that for every \(\epsilon>0\) there is \(\tau(\epsilon)>0\) for which \(q\in I\), \(D\le\kappa_0\) and \(T\le\tau(\epsilon)\) imply
\[
                      \beta_q(G)\le L(q)+(K(q)+\epsilon)T .
\]
At each \(q\) the first-order multiplier \(K(q)\) is sharp, including for even-order finite graphs of minimum degree at least \(n/3\). In every neighbourhood of \(D=T=0\) there are also graphs with \(\beta_q>L(q)+K(q)T\). These statements hold for minimum-cost physical sets of cardinality \(\lfloor qn\rfloor\), by rounding in the upper bound and taking sufficiently large finite approximations in the lower constructions. Use \(K(q)/6\) with the labelled triangle density.

## Reduction to a five-variable inequality

Suppose that \(q\in I\) varies along a sequence with \(D\le\kappa_0\), \(T\to0\) and \(\beta_q\ge L(q)\). After a subsequence \(q\to q_*\). The half functional is cut-continuous at fixed mass and changes by at most the change in mass, by extending or restricting a selector. Every graphon cut limit \(W\) is triangle-free, has mean degree shortfall at most \(\kappa_0\) by cut continuity, and satisfies \(\beta_{q_*}(W)\ge L(q_*)\). The [zero-triangle local-density theorem](Mean-shortfall-local-density.md), including its linear stability, forces \(W\) to be the balanced complete five-cycle. One may apply that finite theorem to the ordinary random graph samples of \(W\): triangle density zero makes them triangle-free almost surely; choose \(\kappa_0\) strictly below the finite theorem’s shortfall constant so that sample shortfalls eventually satisfy it, the samples converge in cut distance, and the five-class stability estimates make their edit distance to the balanced template tend to zero. This also proves the graphon equality assertion for varying masses.

Use the physical construction in [the sharp half theorem](Sharp-triangle-supersaturation.md), with classes numbered so that edges have difference \(\pm2\). Its reclassification gives fractions \(w_j=1/5+o(1)\), two-sided edit mass \(o(1)\), a set of marked vertices of mass \(O(T)\), and outside degree at most \(1/100+o(1)\) on the other vertices. All constants are uniform for \(q\in I\). The nominal \(q\)-set fills classes \(i,i+d\) and takes fraction \((q-w_i-w_{i+d})/w_{i+2d}\) of class \(i+2d\), for ten equally likely choices of \(i,d=\pm1\). Put \(u=5q-2\); its limiting pivot fraction is \(u\). The average template cost for either orientation is
\[
 q/5-\tfrac1{10}\sum_i(w_i+w_{i+d})^2\le L(q).
\]
For equal classes let \(Q_{sj}\) be the expected product of the two nominal site fractions. It is \(u/5\) on compatible pairs, \((1+u)/5\) on distinct incompatible pairs, and \((2+u^2)/5\) on equal labels. The largest ratio of an incompatible \(Q_{sj}\) to the mass of its common template neighbours is \(1+u\). The same physical wedge count on unmarked vertices therefore gives expected excess at most
\[
 (1+u+o(1))T_{\rm unmarked}
 +[\,2(1/100+o(1))(1+u+o(1))-u/5+o(1)\,]M_{\rm unmarked}.
\]
The missing-edge coefficient is negative throughout \(I\), and \(1+u<K(q)\).

For a marked vertex with five actual neighbour masses \(z_j\), occupy it exactly when the mass of its nominally selected neighbours is less than \(1/5\). Uniform adjustment on the unmarked pivot class restores *exactly* mass \(q\) at marginal cost \(1/5+o(1)\). The nominal vertex has mean occupancy \(q+o(1)\) and its incident template cost averages \(2L(q)+o(1)\). Its expected excess is thus at most
\[
 \frac{2-u}{25}-
 \frac1{10}\sum_{i,\,d=\pm1}(1/5-z_i-z_{i+d}-u z_{i+2d})_+ +o(1).
\]
As in the half proof, errors per marked vertex give \(o(T)\) after integration, and interactions of two marked vertices cost \(O(T^2)\). It remains to bound this excess by \(K(q)E(z)+o(1)\), where \(E(z)=\sum_i z_i z_{i+2}\le t_v+o(1)\) for the actual triangle mass incident to the vertex. Then triangles touching exactly one marked vertex are counted once.

Scale \(y=5z\) and clip coordinates to \([0,1]\), with uniform error \(o(1)\). The required numerical inequality is \(G_u(y)\ge0\), where
\[
 G_u(y)= 2(2+u)^2(2-u) E(y)
       +5\sum_{i,\,d=\pm1}(1-y_i-y_{i+d}-u y_{i+2d})_+
       -10(2-u).
\]
The admissible \(u\)-interval is \([1249/2500,1251/2500]\). We prove the full interval in three regions by rational arithmetic. [Exact interval verifier](verify_triangle_supersaturation_mass.mjs) · [Native JavaScript replay](triangle-supersaturation-mass-replay.json).

### The box around the uniform vector

Here \(7/20\le y_i\le9/20\) for all \(i\). Put \(x=1/(2+u)\), \(h=y-x{\bf1}\), and \(\ell_{i,d}h=h_i+h_{i+d}+u h_{i+2d}\). We have \(G_u(x{\bf1})=0\). Its linear and hinge terms around this point add up exactly to
\[
 \sum_{i,d}\big[(4-2u)(\ell_{i,d}h)_++(1+2u)(-\ell_{i,d}h)_+\big].
\]
The remaining term is \(2(2+u)^2(2-u)E(h)\). At \(u=1/2\),
\(\sum|\ell_{i,d}h|\ge(5/8)\sum|h_i|\). To verify this, subdivide by the ten forms and the five coordinate hyperplanes. The inequality is linear on each pointed sign cone, and it suffices to test its independent four-plane intersections (either orientation gives the same test). Cofactor enumeration gives 1,325 nonzero rays with multiplicities; 60 reach equality. At general \(u\), the sum decreases by at most \(2|u-1/2|\sum|h_i|\). The displayed linear terms are therefore at least \(1.99(5/8-2/2500)\sum|h_i|\). The absolute quadratic loss is at most \(19\|h\|_\infty\sum|h_i|\), and \(\|h\|_\infty<0.06\). The difference is positive unless \(h=0\).

### The five boxes around a complete template neighbourhood

Let \(v\) be the indicator of the two neighbours of one label \(s\), and suppose \(\|y-v\|_\infty\le1/8\). The adaptive occupancy minimizes its cost plus the mass correction on each selector. We can upper bound it by the fixed nominal occupancy of label \(s\); its excess equals \(\sum_j Q_{sj}(y_j-v_j)/5\). It follows that
\[
 G_u(y)\ \ge\ 10K(q)E(y)-50\sum_jQ_{sj}(y_j-v_j).
\]
This lower bound vanishes at \(v\). In each inward direction \(h=y-v\), its linear coefficient times \(|h_j|\) equals \(10u\) at either of the two occupied sites, \(10(K(q)-1-u)\) at either distinct incompatible label, and \(20K(q)-10(2+u^2)\) at \(j=s\). Every coefficient exceeds \(3.6\) for the stated range. The quadratic loss is at most \(10K(q)\|h\|_\infty\sum|h_j|< (19/8)\sum|h_j|\). This proves the claim on all five boxes. Equality is possible only at \(y=v\).

### The complement of those boxes

Set \(\Psi=(4/5)G_{1/2}\). The checker recursively bisects integer dyadic boxes along a longest side starting at \([0,1]^5\). A box contained in either of the preceding regions is discharged by its analytic bound. Else, at midpoint \(c\), the central hinge terms admit the supporting linear form using slope zero on zero hinges; the only quadratic error term is \(15E(y-c)\). Writing \(r_i\) for the half widths, the rigorous lower bound is
\[
 \Psi(c)-\sum_i|\partial_i\Psi(c)|r_i-15\sum_i r_i r_{i+2}.
\]
Here the chosen subgradient is combined with the exact derivative of the quadratic. The test accepts the box when this lower bound is at least \(1/40\). Its 14,385 visited boxes form a binary subdivision tree of maximum depth 34, with 7,083 interval lower bounds, 105 exits to the uniform box, five exits to template boxes and zero unresolved pieces. Every quantity in the test is integer after a common dyadic scaling.

Since \(E(y)\le5\), \(|[2(2+u)^2(2-u)]'|\le3\), and each of the ten hinges changes by at most \(|u-1/2|\), we have \(|G_u-G_{1/2}|\le75/2500=3/100\). The central lower bound on every remaining box is \(G_{1/2}\ge(5/4)(1/40)=1/32>3/100\). This proves the hinge inequality uniformly and completes the upper bound.

## First-order rigidity of all extremizing sequences

The extremizing perturbation is unique in cut distance at scale \(T\). Suppose \(q\in I\) varies and \((\beta_q-L(q))/T-K(q)\to0\) along \(D\le\kappa_0\), \(T\to0\), \(T>0\). Then, up to relabelling and an error \(o(T)\) in cut distance, the graph is the following explicit model:
* an independent exceptional block of mass \(b=(125q^2+o(1))T\),
* a balanced complete five-cycle on the remaining mass,
* constant edge value \(p=1/(5q)\) between the two pieces.

Indeed \(K(q)-(1+u)\) is uniformly positive and the low-low missing-edge coefficient is uniformly negative. Hence all-unmarked triangles and missing unmarked-unmarked edge mass are \(o(T)\). The wedge count then also gives \(o(T)\) extra unmarked-unmarked edges. For marked vertices the integral of \(G_u(5z)\) is \(o(T)\), with coordinate clipping as above. The three regional proofs show that its only zeros are the five complete-neighbour vectors and \((1/(2+u)){\bf1}\), uniformly separated from every compact complement. The marked vertices have minimum outside-neighbour mass \(>1/100-o(1)\), so none of the complete-neighbour vectors is a limit of their vectors. Thus
\[
 \int_B\sum_j |z_j-p/5|=o(T).
\]
Here and below integrals are on normalized physical vertex mass. Since \(E(z)\) and the true local triangle mass \(t_v\) differ by at most the two-sided template edit mass \(o(1)\) uniformly, it follows that \(T=b\,p^2/5+o(T)\). Triangles involving two marked vertices have mass \(O(b^2)\). This gives the claimed value of \(b\).

The choices of marked occupancy are now free at first order. For each of the ten selectors, the mass of nominally selected neighbours at \(v\in B\) differs from \(1/5\) by \(o(T)\) after integration over \(B\), uniformly in the choice of selector. Thus choosing any subset \(A\subseteq B\) and making the same uniform low-pivot mass correction changes the upper estimate by only \(o(T)\), uniformly over all ten choices of \(A\). The mean cost is at most \(\beta_q+o(T)\). Each individual cost is at least \(\beta_q\), hence is also at most \(\beta_q+o(T)\).

Let \(c_j\) denote the unmarked class masses. With \(A=\varnothing\), the actual costs for the two orientations with full classes \(i,i\pm1\) are \(c_i(q-c_i-c_{i\pm1})+o(T)\), because their unmarked subgraph differs from the complete template by \(o(T)\). Subtracting shows \(c_i(c_{i+1}-c_{i-1})=o(T)\). The five classes have mass bounded below, and steps of two generate all five labels. Hence \(c_j=(1-b)/5+o(T)\).

To recover the cross density in the cut norm, fix \(A\subseteq B\), an unmarked pivot class \(P\), and a subset \(S\subseteq P\). Start with the preceding \(q\)-selector taking precisely \(A\) on the marked block. On \(P\) perturb its constant occupancy by either sign of \(h=\tfrac1{10}(\mathbf1_S-\mu(S)/\mu(P))\); both signs preserve the total mass and remain feasible. The average of the two new costs differs from the old one by \(o(T)\), since its only quadratic correction comes from extra unmarked edges inside \(P\). Both new costs are at least \(\beta_q\), so their difference is \(o(T)\). The complete unmarked template contributes zero to their difference by \(\int_P h=0\), and all unmarked edits contribute \(o(T)\). The remaining difference is \(2\int_{A\times P}W(v,x)h(x)\). Combining this with \(\int_{A\times P}W=p\mu(A)\mu(P)+o(T)\), already given by the row masses, yields
\[
 \sup_{A\subseteq B,\;S\subseteq P}
 \left|\int_{A\times S}(W-p)\right|=o(T).
\]
All estimates were uniform over the two chosen subsets. The marked-marked square has area \(O(T^2)\), and moving \(o(T)\) mass makes the five unmarked classes exactly balanced. These observations give the claimed cut-distance approximation. Conversely the model has the first-order optimum computed below; \(o(T)\) cut error preserves both the \(q\)-set cost and triangle density to this precision.

### The full density curve of a sharp sequence

Fix an extremizing mass \(q_0\in I\), and put \(p=1/(5q_0)\). On every compact subinterval of \(2/5<r<3/5\), the same sequence has the simultaneous profile
\[
 \frac{\beta_r-L(r)}{T}
 =\frac5{p^2}\left[\frac{4/5-r}{5}-(1/5-pr)_+\right]+o(1).
\]
Indeed the cut-distance comparison is uniform over all selectors, whatever their mass. In the explicit model, marking an amount \(h\in[0,b]\) leaves original fractional mass \((r-h)/(1-b)\) strictly within the linear base profile on the given compact interval. Expanding that profile and the cross term \(ph(r-h)\) gives \(L(r)+(4/5-r)b/5+(pr-1/5)h+O(b^2)\), uniformly in \(h,r\). Minimize over \(h\) and use \(b=(5/p^2+o(1))T\). This function has a unique corner and maximum at \(r=q_0\). In particular a half-sharp sequence has normalized correction \(15/8-(25/4)|r-1/2|+o(1)\) across the entire open central mass interval, locally uniformly. Distinct masses in \(I\) cannot be simultaneously sharp for one sequence.

## Exact edge-repair costs on those sequences

The minimum normalized edge deletion needed to make an extremizing sequence triangle-free is
\[
               (15q+o(1))T .
\]
The same cost suffices to make it homomorphic to the five-cycle. For the upper bound, remove the \(o(T)\) off-template edges within the unmarked graph, remove the \(O(T^2)\) edges within \(B\), and join each marked vertex only to its existing neighbours in a fixed compatible pair of base classes. This deletes \((3p/5)b+o(T)\) edges in normalized units.

Conversely any competitive triangle-free deletion has cost \(O(T)\). In the remaining graph only \(O(T)\) mass is absent in the five originally complete unmarked pairs. At a fixed marked vertex, call a class substantial if its surviving unmarked neighbour mass exceeds the square root of this global missing mass. Two substantial classes cannot be consecutive in the five-cycle graph, since every intervening neighbour pair would have to be missing. At most two classes can therefore be substantial. The total surviving unmarked neighbour mass is at most the sum of the two largest original row entries plus \(o(1)\). Integrating the row-mass control gives at most \((2p/5)b+o(T)\), against the initial \(pb+o(T)\). This proves the matching deletion lower bound.

The minimum normalized two-sided edit distance to a complete five-cycle with all five physical class sizes as equal as possible is
\[
           ((50q^2+5q)+o(1))T .
\]
For ordinary graphs, \(nT\to\infty\) along every extremizing sequence. Otherwise the \(b n\) marked vertices have bounded positive number, and one of them with the prescribed positive row sum has mass comparable to \(T\). Testing its singleton and its own neighbours in one unmarked colour contradicts the established \(o(T)\) cross discrepancy because \(0<p<1\). Thus the \(O(1/n)\) rounding of balanced physical class sizes is negligible. The unmarked groups are balanced to \(o(T)\); prescribe equitable final sizes and distribute marked vertices accordingly. The unmarked edits cost \(o(T)\) and marked-marked pairs cost \(O(T^2)\). Each marked vertex should join precisely two base classes; its row proportions give \((2(1-p)+3p)b/5+o(T)\) cross disagreements.

For the lower bound compare any complete template within \(O(T)\) edits. Its labels on all but \(o(1)\) unmarked mass agree with the preceding labels up to a dihedral permutation. Indeed any limiting matrix of overlaps between the two partitions yields a map from each of the five original labels to its positive-overlap new-label set. Every independent choice of one label per set must define a cycle homomorphism (incompatible pairs of positive mass would incur positive edit distance). Every endomorphism of the five-cycle is an automorphism by the five-step winding condition. Its values at four vertices determine the fifth, hence each overlap set is a singleton. Returning to the finite sequence, the \(o(1)\) misassigned base mass changes the cross comparison by only \(o(b)=o(T)\). The same cross disagreement is therefore forced for every competitive partition.

## Sharp lower examples and failure of the endpoint inequality

For a uniform independent exceptional block of mass \(e\), set its cross-edge probability with a balanced complete five-cycle base to \(p=1/(5q)\). If \(h\in[0,e]\) is the captured exceptional mass, the density of the selected base portion in the normalized cycle is \((q-h)/(1-e)\in[2/5,3/5]\) for small enough \(e\), uniformly on \(I\). The exact base profile on this interval is \((q'-2/5)/5\). Thus after optimizing the base, the linear-in-\(e\) change in total cost is \((4/5-q)e/5\), uniformly in \(h\): its linear-in-\(h\) coefficient at \(e=0\) is \(pq-1/5=0\). The triangle cost is \(ep^2(1-e)^2/5\), giving the displayed sharp asymptotic multiplier \(K(q)\).

For the strict fixed-multiplier obstruction let the exceptional internal edge value be \(s=2/3\) and choose
\[
 p_e=\frac{1/5-(1/5+s/2)e}{q-e}.
\]
At fixed captured exceptional mass, the exact minimum is
\[
 L(q)+\frac{4/5-q}{5}e-\frac{2}{25}e^2
 + (q p_e-1/5+e/5)h + (s/2-p_e)h^2.
\]
For small \(e>0\) the quadratic is strictly concave and its endpoint values at \(0,e\) coincide. Its extra last two terms consequently have minimum zero. The unordered triangle density is
\[
 T=e(1-e)^2p_e^2/5+(1-e)e^2p_e^2s/2+e^3s^3/6 .
\]
Expanding the rational formulas gives
\[
 \beta_q-L(q)-K(q)T
 =\left[-\frac2{25}+(4/5-q)\left(\frac{17}{15}-\frac2{5q}\right)\right]e^2+O(e^3).
\]
The coefficient is positive uniformly on \(I\), even on \([0.499,0.501]\), where \(4/5-q\ge0.299\) and \(2/(5q)<0.802\). The Taylor remainder is uniform since the denominators stay bounded from zero.

All block degrees exceed \(1/3\) for sufficiently small \(e\). At each fixed \(e,q\) approximate by large even-order finite graphs with the five base pairs complete and independent Bernoulli entries on the fractional-density pairs. Cut discrepancy and the maximum normalized degree deviation converge to zero in probability, by Hoeffding's inequality and unions over cuts and vertices. The triangle and fractional \(q\)-set minima converge as well. Ordinary floor \(q\)-sets have minimum within \(1/n\) of the fractional one, by rounding down at most one fractional coordinate and adjusting the selected mass by at most \(1/n\). Taking the approximation error \(o(e^2)\) realizes both sharp conclusions on genuine finite simple graphs.


## An exactly regular sharp family at mass one half

At \(q=1/2\) the sharp slope \(15/8\) persists for finite graphs in which **every** vertex has degree exactly \(2n/5\). In the deterministic subset construction of the half proof, take five copies of each equally weighted exceptional tuple. Give these copies labels in \(\mathbb Z/5\) and put all allowed five-cycle edges between their labels, independently of the tuples. Each exceptional vertex now sees \(2/5\) of the exceptional mass as well as \(2/5\) of the base. Every base vertex also sees \(2/5\) in both groups. Rational twin blow-ups therefore have the asserted exact physical degrees.

The only added edges were internal to the exceptional block, of total mass \(e^2/5\). This changes the half minimum by \(O(e^2)\). A pair of adjacent exceptional labels has independent uniform neighbour tuples, hence their mean base codegree is \((2/5)^2(1-e)\). There are no all-exceptional triangles, giving exactly \(T=(4/125)e(1-e)\). Taking \(s\to\infty\) in the subset construction, then \(e\to0\), proves the regular first-order claim.

For fixed \(q\ne1/2\) in this interval, a sequence with all degrees within \(o(1)\) of one common value cannot reach the unrestricted \(K(q)\). Its cut limit first forces that common value to tend to \(2/5\). The positive marked mass in the rigidity conclusion has mean degree \(p+o(1)=1/(5q)+o(1)\), a different constant. This rules out a sequence attaining the same limiting multiplier under that pointwise regularity assumption.
