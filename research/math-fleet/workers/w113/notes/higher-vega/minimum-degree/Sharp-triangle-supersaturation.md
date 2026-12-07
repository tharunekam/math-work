# The sharp first-order triangle cost for a nearly extremal half

Let \(G\) be a finite simple graph with probability measure uniform on its \(n\) vertices. Write \(D=n^{-2}\sum_v(n/3-d(v))_+\), \(T=\#K_3(G)/n^3\), and \(\beta\) for the minimum unordered normalized edge mass of a fractional half. Then
\[
 \limsup_{\substack{D+T\to0\\ T>0}}
       \frac{\beta-1/50}{T}=\frac{15}{8}.
\]
Consequently, for every \(C>15/8\) there is an absolute \(\kappa(C)>0\) such that \(D,T\le\kappa(C)\) imply \(\beta\le1/50+CT\). The same sharp statement holds for integer floor halves. With the usual labelled graphon triangle density \(t(K_3,G)=6T\), the sharp multiplier is \(5/16\). The lower examples have minimum degree at least \(n/3\). The last section gives examples violating the fixed positive-error inequality with \(C=15/8\).

## Five classes and vertices with many outside neighbours

It suffices to follow a sequence with \(D,T\to0\), \(T>0\) and \(\beta\ge1/50\). Put all normalized counts on the original physical vertex set. By cut compactness every limiting graphon is triangle-free with degree at least \(1/3\) almost everywhere and half value at least \(1/50\). The [closed-degree graphon inverse](endpoint/Closed-degree-graphons.md) makes it a balanced complete five-cycle blow-up. Randomly rounding the five class labels on a common coupling gives an actual partition with class masses \(1/5+o(1)\) and total two-sided edit mass \(o(1)\). All arguments can pass to subsequences. [Detailed signed cut rounding](Mean-deficiency-equality.md).

Index the template classes by \(\mathbb Z/5\), with edges of difference \(\pm2\). For each vertex let \(z_j\) be its normalized neighbour mass in the initial class \(j\). Choose a new label minimizing the outside neighbour mass \(a=\sum_j z_j-\max_i(z_{i-2}+z_{i+2})\). All but \(o(1)\) of the physical mass keeps its old label, since a vertex with \(o(1)\) incident edit mass sees almost all of each of its correct two classes, and every other label misses one of them. Thus the new complete template \(H\) still has class fractions \(w_i=1/5+o(1)\), missing mass \(o(1)\), and is \(o(1)\) away from the original graph.

Fix \(r=1/100\). Mark as high precisely those vertices with initial \(a>r\); denote their set by \(B\) and its mass by \(b_B\). For \(E(z)=\sum_i z_i z_{i+2}\), the lighter endpoint of each of the five edges of the colour cycle gives a vertex cover of total weight at most \(\sqrt{5E(z)}\), by Cauchy–Schwarz. The minimum cover weight is \(a\), since the maximum independent weight is a pair \(z_{i-2}+z_{i+2}\). If \(t_v\) is the unordered normalized neighbour-edge mass at \(v\), then \(E(z)\le t_v+o(1)\) uniformly, as all absent edges in compatible initial classes have mass \(o(1)\). Every high vertex therefore has \(t_v\ge r^2/10\) eventually. Since \(n^{-1}\sum_v t_v=3T\), we have \(b_B=O(T)\). Every low vertex has outside degree at most \(r+o(1)\) in the new colouring. These estimates allow constants depending on the fixed \(r\), uniformly along the sequence.

## The ten physical half selectors

Choose \(i\in\mathbb Z/5\) and a sign \(d=\pm1\) uniformly. The nominal half includes the two full independent classes \(i,i+d\) and the common fraction \(p=(1/2-w_i-w_{i+d})/w_{i+2d}=1/2+o(1)\) of class \(i+2d\). Denote its five fractions by \(p_j\). Its cost on \(H\) is \(w_i(1/2-w_i-w_{i+d})\); averaging over \(i\) gives \(1/10-\frac1{10}\sum_i(w_i+w_{i+d})^2\le1/50\). At equal masses the mean products \(Q_{jk}=\mathbb E[p_jp_k]\) are \(1/10\) on template edges, \(3/10\) on unequal incompatible pairs and \(9/20\) for identical colours. At the actual masses they differ by \(o(1)\).

First compare only low-low edges with their costs in \(H\), using the nominal fractions. An extra low-low edge \(uv\) has mass \(m_{uv}=1/5+o(1)\) of common template neighbours among the low vertices for unequal incompatible labels, or \(2/5+o(1)\) for identical labels. In either case \(Q_{uv}/m_{uv}\le3/2+o(1)\). Every such potential common neighbour either completes an actual low triangle with two template edges or exhibits a missing low-low template edge. Such an actual triangle has exactly one extra edge and is counted once. A missing edge is charged by at most \(2(r+o(1))n\) choices of the extra neighbour, since each endpoint is low. Writing \(M_{LL}\) for the normalized missing low-low mass and \(T_{LLL}\) for all-low triangle mass, the expected low-low excess is at most
\[
 (3/2+o(1))\,T_{LLL}
 +\big[2(r+o(1))(3/2+o(1))-(1/10-o(1))\big]M_{LL}
 \le (3/2+o(1))T_{LLL}.
\]

Treat a high vertex separately on each of the ten halves. Now \(z_j\) means its neighbour mass in the **new** classes. If \(g=\sum_jp_j z_j\), take occupancy \(\sigma=1\) when \(g<1/5\) and \(0\) otherwise. The total change from nominal high occupancy is \(\Delta=O(b_B)\). Correct the occupancy on the *low portion* of the pivot class by its constant increment \(-\Delta/\mu(\text{low pivot})\). This is feasible since the nominal pivot fraction tends to \(1/2\) and the low pivot mass tends to \(1/5\). It restores the exact mass \(1/2\).

The cost of this last correction is \(-(1/5+o(1))\Delta+O(b_B^2)\). Indeed, the mean weighted degree from the low pivot into the selected vertices tends to \(1/5\), as it meets one of the two full classes by a complete template pair and the entire physical edit mass is \(o(1)\). Changes to high neighbours alter this mean by \(O(b_B)\); the quadratic correction within the pivot is \(O(b_B^2)\). Thus uniformly on these ten halves, errors in this derivative contribute \(o(T)\), even if the initial edit mass converges slowly.

For a high vertex with assigned label \(s\), its nominal incident template cost is \(p_s\sum_{j\sim s}p_jw_j\). Subtract its nominal contribution, include its new actual incident contribution, and charge \(-(\sigma-p_s)/5\) for exact mass restoration. High-high costs counted twice this way cost only \(O(b_B^2)\). In expectation, \(\mathbb E p_s=1/2+o(1)\) and \(\mathbb E[p_s\sum_{j\sim s}p_jw_j]=1/25+o(1)\). Hence the resulting excess per unit high mass is at most
\[
 L(z)+o(1),\qquad
 L(z)=\frac3{50}-\frac1{10}\sum_{i,\,d=\pm1}
   \left(\frac15-z_i-z_{i+d}-\frac12z_{i+2d}\right)_+ .
\]

## The finite inequality for a high vertex

For \(0\le y_j\le1\), the following inequality holds:
\[
  15\sum_i y_i y_{i+2}
  +2\sum_{i,\,d=\pm1}(2-2y_i-2y_{i+d}-y_{i+2d})_+\ \ge\ 12.
\]
Putting \(y=5z\) yields \(L(z)\le(15/8)E(z)\). The actual coordinates satisfy \(5z_j\le 1+o(1)\); clipping to \([0,1]\) changes these fixed continuous piecewise polynomials by \(o(1)\) uniformly.

The exact verifier subdivides the five-dimensional box by its ten displayed hinge planes. On each closed cell the expression is quadratic. Select a global minimizer on a face of least possible dimension. Its derivative vanishes on all tangent vectors to that face. Its restricted Hessian is nonsingular: otherwise a tangent null direction preserves the value from the stationary point until it reaches a proper face, contrary to the choice of dimension. Taking independent active equations spanning the face's affine hull gives an invertible Lagrange system (a vertex uses just its five independent equations). The verifier enumerates all such sets of at most five equations, all signs of the inactive hinge forms, and all compatible stationary points. At an identically active hinge its tangent derivative is zero. It uses fraction-free integer determinants and evaluates the resulting rational slacks exactly. The replay covered 16,930 systems, 11,120 nonsingular, with 581,348 sign/stationary candidates and 10,699 within their own cells. None had negative slack. The zero points returned among these candidates were the five complete neighbour vectors and the constant vector \((2/5,\dots,2/5)\). [Exact verifier](verify_triangle_supersaturation.mjs) · [Original integer replay](triangle-supersaturation-replay.json).

The normalized original triangle mass incident to each high vertex is at least \(E(z)-o(1)\), by the missing-template bound in the new classes. Each triangle containing exactly one high vertex is counted once in this sum. Triangles with two or more high vertices contribute \(O(b_B^2)\) in total. Therefore the high-vertex excess is at most \((15/8)T_{\text{with high}}+o(T)\). Combining it with the low-low excess and the nominal template cost proves the upper limit. The case \(T=0\) is the [exact mean-deficiency theorem](Mean-deficiency-equality.md). Compactness of a violating sequence proves the claim for each fixed \(C>15/8\).

## Sharp finite examples of minimum degree at least one third

Start with five equal complete five-cycle classes of total mass \(1-e\) and an independent exceptional class of mass \(e\). First consider the ideal graphon with edge value \(2/5\) on every cross pair between the exceptional class and the original classes. Let \(h\in[0,e]\) be selected exceptional mass. In the normalized original cycle the selected fraction is \(q=(1/2-h)/(1-e)\in[2/5,3/5]\) for \(0<e\le1/6\). The exact minimum on the balanced cycle is \((q-2/5)/5\): transfer mass between two partially occupied classes to an endpoint of no greater cost, using concavity along that edge of the box. Two full independent classes and the residual next to just one attain the bound; adjacent full classes already cost \(1/25\). The whole ideal half cost, optimized at fixed \(h\), is
\[
 \frac1{50}+\frac{3e}{50}-\frac{2e^2}{25}
       +\frac{eh}{5}-\frac{2h^2}{5}.
\]
Its minimum occurs at \(h=e\), giving \(1/50+3e/50-7e^2/25\). All triangles have exactly one exceptional vertex and \(T=(4/125)e(1-e)^2\). The ratio tends to \(15/8\).

There is a deterministic finite realization of the same sharp limit. Take \(s\) divisible by five, with \(s\) equal-coordinate types in each original class. The exceptional types are all five-tuples of subsets selecting exactly \(2s/5\) of the \(s\) types in each class, with the uniform distribution on tuples. Join each exceptional type to its prescribed neighbours. For rational \(e\), blow up the given rational weights equally into physical vertices. Original vertices have normalized degree \(2/5\), exceptional ones \(2(1-e)/5\), so \(D=0\) throughout. The unordered triangle density is exactly the ideal value.

For any choice of physical low fractions in \([0,1]\), the exceptional neighbour sum is the sum of five independent samples without replacement with coordinate weights \((1-e)/(5s)\). Its variance is at most \(1/(20s)\) because distinct sample indicators have nonpositive covariance and each has variance at most \(1/4\). Uniformly over all exceptional selectors in \([0,1]\), Cauchy–Schwarz bounds their change in cross energy from the ideal value by \(e/\sqrt{20s}\). Hence the true finite minima differ from the displayed ideal ones by at most \(e/\sqrt{20s}\). Take \(s\to\infty\), \(e\downarrow0\), and multiply all clone counts by two to ensure an even order. Mass-transfer rounding to an endpoint then makes the fractional and actual half minima agree.


## The endpoint multiplier fails for every positive error allowance

Take the same balanced five-cycle base, with exceptional internal edge value \(s=2/3\) and exceptional-to-base edge value \(p=(6-16e)/(15(1-2e))\). For \(0<e\le1/10\), all degrees exceed \(1/3\) and \(s/2<p\). At captured exceptional mass \(h\) the ideal minimum equals
\[
 1/50+3e/50-2e^2/25+(p/2-1/5+e/5)h+(s/2-p)h^2 .
\]
The choice of \(p\) gives equal minima at the endpoints \(h=0,e\). Classifying triangles by their number of exceptional vertices gives
\[
 T=(1-e)^2e p^2/5+(1-e)e^2p^2s/2+e^3s^3/6.
\]
Direct substitution yields the strict gap
\[
 \beta-1/50-(15/8)T
 =\frac{e^2(27-35e-28e^2-116e^3)}{1350(1-2e)^2}>0 .
\]
For each fixed rational \(e\) in that range, split the six blocks equitably up to rounding and choose independent edges on each fractional-density pair with the indicated probabilities. As their sizes tend to infinity, the cut discrepancy tends to zero (Hoeffding and a union bound over all cuts) and every normalized degree tends uniformly to its block value (the same inequality with a union bound over vertices). Continuity of the half functional and triangle density preserves the strict displayed gap for some finite simple graph with \(D=0\). The order may be chosen even. Sending \(e\) to zero disproves the exact endpoint multiplier in every neighbourhood, while preserving the sharp limiting constant.
