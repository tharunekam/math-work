# An explicit subthreshold window for a tight induced six-cycle

Let \(G\) be a maximal finite triangle-free graph on \(n\) vertices. Suppose it contains an induced six-cycle such that every vertex of \(G\) sees at most two of its six landmarks. Put \(k=\delta(G)\) and \(r=n-3k\). If
\[
                 0\le r/n\le10^{-320},
\]
then \(G\) contains a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. The same conclusion holds for every spanning subgraph of such a \(G\). There is no restriction on which outer matchings are active, which core pairs are occupied, how small any core class is, the order of the three capacities, or membership of the measured parameters in any certificate. The bound applies to every order with \(\delta\ge\lfloor n/3\rfloor\) and \(n\ge2\cdot10^{320}\) in this landmark branch. The [uniform subthreshold theorem](../Uniform-subthreshold-ordered-hosts.md) gives the larger qualitative context. We prove a numerical sufficient radius for this six-cycle branch.

### A positive comparison measure with no assumptions on support size

Write the six-cycle as \(K_{3,3}\) minus the pairs \(E_iO_i\). The normal types \(A_i,B_i,X_i\), of counts \(a_i,b_i,x_i\), see respectively the two other even landmarks, the two other odd landmarks, and \(E_i,O_i\). Every \(A_i,B_i\) contains a landmark. Every \(X_i\) is inhabited by maximality applied to the nonedge \(E_iO_i\). All other vertices are exceptional.

For landmark excesses \(e_j=\deg(j)-k\), singleton counts \(q_j\), and zero-type size \(n_0\), one has \(\sum(e_j+q_j)+2n_0=2r\). In particular \(r\ge0\). The [rounded incidence identities](Rounded-six-landmark-defects.md) apply to every \(r\), since they are obtained by summing the six incidence equations. With \(\epsilon=r/n\), let \(t_i=(a_i+b_i)/(2n),\ s=\sum t_i,\ U_i=t_i+1/3-s\). The signed class vector \((t_i,t_i,U_i)\), zero on exceptions, has total mass one and \(L^1\)-distance at most \(7\epsilon\) from truth. Indeed \(|a_i-b_i|\le r\); each core deviation is \((\beta_i-r/3)/n\) with \(\sum|\beta_i|\le r\); and exceptional mass is at most \(2\epsilon\). In particular \(U_i\ge-2\epsilon\). The case \(r=0\) is the [closed-degree theorem](../Closed-one-third.md); take \(\epsilon>0\).

Form a *positive* comparison before applying the geometric lemmas. Mix the formal class vector in proportion \(100\epsilon\) with the uniform nine-class vector (ideal parameters all \(1/9\)). Its new \(U_i\) are positive and its distance from the physical weights is at most \(104\epsilon\) in total variation. Spread each normal mass in proportion to original vertex weights in its class. Then every original vertex, including a zero-weight exceptional vertex, retains degree at least \(1/3-105\epsilon\), since total variation bounds the weight change on every neighborhood. All nine normal classes contain positive vertices. Henceforth use these ideal \(t_i,U_i\); call \(e_0=105\epsilon\). We maintain a common upper \(e\) for the pointwise degree loss and for total variation from the original physical measure.

### Circular alternatives

Set \(\rho_0=10^{-44}\). If some \(U_i\le\rho_0\), [the two-triplet order](Rounded-vanishing-circular-approximation.md) makes the graph cyclic after deleting at most \(U_i+6e^{1/3}\) at the current weights. If no outer diagonal is active, place the outer six-cycle as one column; the core triple itself has internal degree floors \(1/3-2t_i-e\), whose nominal sum is its mass. The same tripartite order costs at most \(6e^{1/3}\). These upper bounds apply to subgraphs with arbitrary missing allowed edges.

Here is a further circular alternative for a unique active \(A_iB_i\). If \(X_jX_k\) is empty for the two passive phases, make an initial shell in the cyclic order
\[
                  A_j,\ B_k,\ X_k,\ A_k,\ B_j,\ X_j .
\]
All its possible edges are on this cycle: the two passive diagonals and the opposite core pair are absent. Each of the three remaining classes sees only its own designated opposite pair in this shell. Their internal tripartite floors are \(U_i-e,U_i-e,t_i-(1/3-s)-e\). Their nominal sum is their total mass. Order this inner triple by the same lemma, permuting the phases if needed to put its shell attachment after the matching opposite pair. This costs at most \(6e^{1/3}\) and requires no equality between passive masses.

If instead an *incident* core pair \(X_iX_j\) is absent, let \(m_i\) be the minimum weight of a vertex cover of the active diagonal. Every \(z\in X_i\) misses a cover of that diagonal. Thus \(1/3-e\le2t_i-m_i+U_k\), whence \(m_i\le t_i-t_j+e\). For any vertex of \(X_j\), \(1/3-e\le2t_j+U_k\) gives \(t_j-t_i+e\ge0\). Together they give \(m_i\le2e\). Delete the entire active diagonal at cost at most \(2e\), using a minimum cover and the unit upper bound on each degree. This changes no core degree, so the preceding no-active circularization applies with its original floors and cost.

To return any of these constructions to the original uniform graph, assign any currently zero-weight vertices arbitrary sites and delete all non-host edges. A fixed unordered edge set changes its mass by at most \(e\) under a total-variation change \(e\) of capacities (use the product-measure coupling). Thus the genuine physical deletion is at most \(\xi=\rho_0+3e+6e^{1/3}\). The host completion's mean positive shortfall from \(1/3\) is at most \(\epsilon/3+2\xi\), by its containment of all nondeleted original edges. For the error values below both are less than \(10^{-42}\), so [the mean-deficit cyclic theorem](Mean-deficit-cyclic-halves.md) supplies the stated half.

### Reducing several diagonals without a polynomial-domain assumption

We may assume all \(U_i\ge\rho_0\). At each of at most two stages use the cover-reduction argument of [the multiactive comparison](Rounded-multiactive-middle.md), up to but excluding its middle-atlas hypothesis. That stage uses only strictly positive ideal class masses, the measured degree error on every original vertex, the true common neighbors of the original distinguished landmarks (including any zero-weight singleton), and \(e\le\rho_0/4\). With two active diagonals it supplies either a genuine half at most \(1/64+29e/3\), or a small cover of an active outer pair. With three active it supplies such a cover. The direct half adds at most \(e/2\) on return to the original weights. A cover is zeroed and its mass moved inside each of its two classes to their designated matching-isolated landmarks. It preserves all nine masses, all positive core vertices and all available original common-neighbour witnesses.

In each cover step replace \(e\) by \(F e\), where
\[
              F=1+16(1+15/\rho_0)/\rho_0 .
\]
Thus throughout \(e\le F^2(105\epsilon)<10^{-136}\). In particular \(e\le\rho_0/4\) as required. Repeat the cyclic exits above whenever appropriate.

### A projection into the actual one-active domain

Only one diagonal now remains, say \(A_0B_0\), and each core pair has an edge. Write \(T=t_0,\ u=t_1\ge v=t_2,\ J=u+v,\ s=T+J\). At the ends of an \(X_jX_k\) edge the two disjoint \(X_i\) neighbour sets have respective masses at least \(t_i-t_j-e\) and \(t_i-t_k-e\). Their total is at most \(U_i\), giving \(t_i\le1/6+e\), for all three \(i\). At the ends of an active edge the horizontal degrees sum to at least \(U_0-2e\) by the same disjointness in \(X_0\). Thus \(2T+J\ge1/3-2e\).

Mix these three parameters with \((1/8,1/8,1/12)\) in proportion \(48e\). This fixed point has \(s=1/3\), all caps at most \(1/6-1/24\), and \(2T+J\ge1/3+1/8\). The mixture gives *exact* nonnegativity of all nine ideal capacities, \(u\ge v\), each \(t_i\le1/6\), and \(2T+J\ge1/3\). Both endpoints describe probability measures on the occupied classes, so the variation change is at most \(48e\). Within each class preserve the current normalized physical distribution. This leaves the set of positive vertices and every active or occupied pair unchanged. With \(b=49e\), every original vertex has degree at least \(1/3-b\), and the true weight distance is at most \(b\). Use the projected \(T,u,v,s\) from now on.

* If \(1/4\le s\le2/5\), these are precisely the constraints of the seven original middle tetrahedra. Apply the generic degree-error version in [the multiactive proof](Rounded-multiactive-middle.md). Its 264 leaves allow \(b\le1/110000\), including all physical transport to uniform and all exceptional singleton alternatives.
* If \(s\ge2/5\), put \(R=1/2-s\in[0,1/10]\). Take the whole \(A\) parity and any \(R\) from \(X_1\cup X_2\); its available mass exceeds \(R\) by \(1/6-T\ge0\). The contribution is at most \(R/6+R^2/4\le23/1200\) by the passive caps and bipartiteness. Applying the true physical weights costs at most \(b/2\).
* If \(s\le1/4\), we have \(T\ge1/12,\ J\le1/6\). Let \(d=u-v\). For \(J+6d^2\ge1/10\) the [robust complementary selector](Rounded-six-landmark-selector-atlas.md) gives at most \(1/36-J/12-d^2/2+b/3\le7/360+b/3\), then add \(b/2\) for transport. For \(J+6d^2\le1/10\), the two true structural margins satisfy
\[
 T-J\ge1/60,\qquad
 1/3-T+v-2J\ge (1/3-3/10-1/72)/2=7/720 .
\]
Indeed \(3J+d\le3/10+d-18d^2\le3/10+1/72\). Also \(u=(J+d)/2\le(1/10+1/24)/2=17/240<1/12\), because \(d-6d^2\le1/24\). These are stronger than the strict \(7b\) partition guards. Both physical pairs have edges. The occupied two-by-two quadrant matching, its sixteen-site domination and its generic 452\(b\) \(L^1\) repair at [the original scalar-error proof](https://github.com/tharunekam/math-work/blob/55687eca6f29614f2b23e354036630bde0746ce4/research/math-fleet/workers/w113/notes/higher-vega/minimum-degree/endpoint/Rounded-complete-one-active-middle.md) use only these guards and \(u,v\le1/12\) for clipping. They give \(17/900+(452/4+1/2)b\) including true-weight transport. This invokes the already-verified 642 Farkas targets and 33,030 physical corner controls on precisely their stated domain.

Every noncyclic upper is strictly less than \(1/50\) at the displayed errors. A finite physical half rounds to \(\lfloor n/2\rfloor\) by transferring mass between two fractional vertices to an endpoint of the feasible interval where its concave quadratic does not increase, then discarding the last possible fraction. [Exact scalar composition](verify_tight_six_window.mjs) · [Replay](tight-six-window-replay.json).
