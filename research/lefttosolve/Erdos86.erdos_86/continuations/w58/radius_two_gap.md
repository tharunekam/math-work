# A strict degree bound in every geometric radius-two ball

Let $H$ be an arbitrary square-free spanning subgraph of $Q_n$, and fix **any** host vertex $x$. If $n\ge100000$, then
$$
\min_{\operatorname{dist}_{Q_n}(x,y)\le2}\deg_H(y)
   < \left(\frac23-\frac1{100000}\right)n.
$$
The point is locality: the ball around the specified vertex must contain a lower-degree vertex, regardless of the degrees elsewhere. The corresponding maximum of the minimum over a radius-one ball is exactly $\lfloor(2n+1)/3\rfloor$. The constant here is chosen for a short exact estimate; no sharp value for radius two or improvement of known global bounds is asserted.

### The local budget

Translate $x$ to the origin. At any vertex $y$ let $R_y$ be its retained axes and $M_y$ its omitted axes, and write $d_y=|R_y|$. For two distinct retained axes, the two far edges cannot both be present. Let $a_y$ count the pairs with **both** far edges missing. Let $c_y$ count ordered pairs $(i,j)\in R_y\times M_y$ for which axis $j$ is still missing at $y^i$. Counting missing axes at each retained neighbor gives the exact identity
$$
 a_y+c_y=\sum_{i\in R_y}(n-d_{y^i})-\binom{d_y}2.
$$
The backwards direction $i$ at $y^i$ is retained and contributes nothing. For each other retained pair the two possibilities contribute one mandatory missing edge, plus one exactly when both are missing. All remaining contributions are $c_y$.

Let $D$ be the minimum degree on the radius-two ball, and suppose $D/n\ge 2/3-10^{-5}$. At the origin and at every singleton center, all retained neighbors have degree at least $D$. The identity gives $D\le d_y\le2(n-D)+1$ and
$$
 a_y+c_y\le L:=n A/2,\qquad A:=2n-3D+1\ge0 .
$$
In particular, for $n\ge100000$ we have $a:=A/n\le4\cdot10^{-5}$. Write $R=R_x$, $M=M_x$, $r=|R|$, $m=|M|$. For the estimates below use
$$
 .666<r/n<.667,\qquad .333<m/n<.334.
$$

### Singleton arcs and triangles

For distinct axes write $i\to j$ when the edge from $\{i\}$ to $\{i,j\}$ is retained. There are no loops. Let $B$ be the simple graph on all axes in which $ij$ is an edge when both $i\to j$ and $j\to i$. A triangle $ijk$ of $B$ contributes to at least one of $a_{\{i\}},a_{\{j\}},a_{\{k\}}$: among the three edges from pairs $ij,ik,jk$ to the triple $ijk$, no two can be retained, because their common singleton has both bottom edges. Two missing edges therefore give a doubly missing far pair at that singleton. A charged singleton and pair determines the whole triangle. In particular, $B$ has at most $nL$ triangles, and $B[M]$ has at most $mL$ triangles.

For $j\in M$, let $k_j=\deg_{B[M]}j$, $W=\sum_j k_j$, $N_j=|\{i\in M:j\not\to i\}|$ (including $j$ itself), and $g_j=|\{i\in R:i\not\to j\}|$. Then $\sum_{j\in M}g_j=c_x\le L$. Put $\alpha_j=|\{i\in R:j\to i\}|$. Since $j$ has no edge back to the origin, $\alpha_j+m-N_j=d_{\{j\}}\ge D$. Its neighbors in $R$ in the bidirected graph number at least $\alpha_j-g_j$. Every edge $jk$ of $B[M]$ consequently has at least
$$
 N_j+N_k-A-g_j-g_k
$$
common bidirected neighbors in $R$: use inclusion–exclusion in the $r$ labels, followed by $2m+r-2D=n+m-2D\le A$. Sum over the edges of $B[M]$, noting that each triangle with one vertex in $R$ is counted once. Since $k_j\le m$, this gives
$$
 T:=\sum_{j\in M}k_jN_j\le(n+m)L+\tfrac12 AW.
$$

We next pass from this bound on missing arcs to a bound on $W$. Give label $j\in M$ integer weight $k_j$ and count ordered triples with replacement, including all choices of their weights. Their total weight is $W^3$. If one specified directed arc of the six between positions is absent, its total weight is at most $mTW$: for the ordered first two positions, sum $k_j$ times the weights of its at most $N_j$ missing successors, each of weight at most $m$. If all six arcs are present, the triple is a triangle of $B[M]$ on distinct vertices and has weight at most $m^3$. Therefore
$$
 W^3\le6mTW+6m^4L.
$$
In normalized units $w=W/n^2$, $W\le m^2$ implies $T/n^3\le.73a$. The last display gives $w^3\le1.5aw+.04a$. Hence $w<.015$: otherwise $w(w^2-1.5a)\ge.015(.015^2-.00006)>.04(.00004)$.

### The degrees of mixed pairs

The total number of directed arcs within $M$ is at most $\binom m2+W/2$. For the mean $\overline\alpha=m^{-1}\sum_{j\in M}\alpha_j$, the first-layer degree bound therefore gives
$$
 \overline\alpha/n\ge D/n-\frac{m-1}{2n}-\frac{W}{2mn}>.475 .
$$
Consider the $rm$ pair sites $\{i,j\}$ with $i\in R,j\in M$. Every pair of outgoing singleton arcs from $i$ to distinct $j,k\in M$ forces a missing edge from one of $\{i,j\},\{i,k\}$ to $\{i,j,k\}$. Such a missing edge determines $i$ and the unordered pair of $M$ labels, so these demands are disjoint. Summing over $i\in R$ gives at least $r\binom m2-mL$ omissions: there are at most $L$ exceptions to a complete system of arcs from $R$ to $M$, each spoiling at most $m-1$ pairs. Similarly, the arcs from each $j\in M$ to two distinct labels of $R$ require at least $\sum_{j\in M}\binom{\alpha_j}2\ge m\overline\alpha(\overline\alpha-1)/2$ omissions. These are disjoint from the first set of demands since the triples have a different number of $M$ labels.

Every mixed pair has degree at least $D$ and at most $n$. Subtracting the counted omissions from $rmn$ and dividing by $rm$ yields
$$
 D \le r+\tfrac12m-\frac{\overline\alpha^2}{2r}
       +\frac Lr+\frac12+\frac{\overline\alpha}{2r}.
$$
The last two terms after $L/r$ sum to at most one. Thus
$$
 D/n < .667+.167-\frac{.475^2}{2(.667)}
       +\frac{.00002}{.666}+.00001 < .666,
$$
contrary to $D/n\ge2/3-10^{-5}$. The argument used only the origin, its singletons and pairs, and the edges incident to those sites.

### Equality at the one-ball threshold

There is also a small exact obstruction, without asymptotics. When $n=3q+1$ and $q\ge2$, a radius-two minimum degree at least $D=2q+1$ would give $A=L=0$. At every center of distance at most one, $d=D$: each pair of its retained directions then has exactly one missing far edge, and every missing axis is retained after a step along any retained edge.

For $i\in M$ and $k\in R$, axis $i$ is retained at $\{k\}$. Thus $i,k$ are two retained axes there; the missing origin-to-$\{i\}$ edge forces axis $k$ to be retained at $\{i\}$. As $\{i\}$ and the origin have the same degree, $R_{\{i\}}=R$. Now choose different $i,j\in M$ and $k\in R$. Axes $i,j$ are both retained at $\{k\}$. At $\{i\}$ axis $k$ is retained and axis $j$ is missing, so axis $j$ is retained at $\{i,k\}$; similarly axis $i$ is retained at $\{j,k\}$. This makes the translated $ij$ square at $\{k\}$ full, a contradiction. The condition $q\ge2$ is necessary for this proof; the cubic square-free $Q_4$ realizes equality for $q=1$.

The companion `radius_two_gap.js` checks the finite budget, triangle, weighted-triple and mixed-pair counts on actual graphs and verifies the numerical comparisons by exact rational cross multiplication. No Lean verification of this theorem is claimed.

### A positive proportion of lower-degree sites close to every high-degree root

The obstruction persists if exceptional sites of low degree are permitted on **both** layers. Set \(D=(2/3-10^{-5})n\), a real threshold, and let the root satisfy \(d_x\ge D\). For \(s=1,2\) define the total shortfall
$$
E_s=\sum_{\mathrm{dist}(x,y)=s}(D-d_y)_+ .
$$
For every \(n\ge100000\),
$$
\max\{E_1/n^2,\ E_2/n^3\}>10^{-6}.
$$
In particular, on at least one of these two spheres, more than \(5\cdot10^{-7}\) of its vertices have degree below \(D-5\cdot10^{-7}n\). If every first neighbor has degree at least \(D\), more than \(10^{-6}\) of the second sphere has degree below \(D-10^{-6}n\). These are statements at a specified root.

Here are the error terms. Continue to write \(A=2n-3D+1,\ L=nA/2,\ a=A/n\). Suppose for contradiction \(e_1=E_1/n^2\) and \(e_2=E_2/n^3\) are both at most \(10^{-6}\). At the root the exact missing-edge budget gives
$$
0\le a_x+c_x\le r(2n-2D-r+1)/2+E_1\le L+E_1.
$$
Hence \(r\le2(n-D)+1+2E_1/r\), and the same strict bands \(.666<r/n<.667\), \(.333<m/n<.334\) hold. At a singleton \(y\), put \(\delta_y=(D-d_y)_+\), and let \(F_y\) sum the deficits of its retained neighbors. Then
$$
a_y+c_y\le d_y(2n-2D-d_y+1)/2+F_y
          \le L+n\delta_y/2+F_y .
$$
The root contributes no deficit, and any pair has only two singleton predecessors, so \(\sum_y F_y\le2E_2\). Thus the bounds on the triangle counts of \(B\) and \(B[M]\) become \(nL+nE_1/2+2E_2\) and \(mL+nE_1/2+2E_2\).

In the common-neighbor count for \(jk\in B[M]\), subtract \(\delta_j+\delta_k\) as well as \(g_j+g_k\). We have \(\sum g_j\le L+E_1\), and each error appears at most \(m\) times. Consequently
$$
T\le(n+m)L+\tfrac12 AW+(n/2+2m)E_1+2E_2,
\qquad
W^3\le6mTW+6m^3(mL+nE_1/2+2E_2).
$$
It follows that \(T/n^3\le.73a+3.168\cdot10^{-6}\) and
$$
w^3\le(1.5a+6.4\cdot10^{-6})w+.04a+.56\cdot10^{-6}.
$$
Since \(a\le.00004\), this forces \(w<.016\): for \(w\ge.016\), the left minus its linear term is at least \(.016(.016^2-.0000664)>.00000216\). When lower-bounding the mean \(\overline\alpha/n\), the additional cost is at most \(e_1/(m/n)\); thus it still exceeds \(.475\).

Finally the mean mixed-pair degree is at least \(D-E_2/(rm)\); the missed outgoing arcs from \(R\) cost at most \(m(L+E_1)\) in the omission count. The final inequality would require
$$
D/n < .667+.167-\frac{.475^2}{2(.667)}
     +\frac{.00002+.000001}{.666}+.00001
     +\frac{.000001}{.666\cdot.333}<.666,
$$
which is impossible. The stated proportions follow by comparing the mean positive deficit to a two-level bound, using \((D-d)_+\le n\) and \(\binom n2<n^2/2\).
