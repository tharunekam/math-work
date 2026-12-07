# The sharp regular second-order envelope at mass one half

Let a finite graph have positive vertex weights adding to one and common weighted degree \(d\). Write \(T\) for the unordered triangle mass, \(\beta\) for the minimum unordered edge mass of a physical half, and \(D=(1/3-d)_+\). Assume \(D\le\kappa_0/2\), with the explicit \(\kappa_0\) of the [unrestricted second-order theorem](Sharp-second-order-triangles.md). Put
\[
                 b_0=125T/4,\qquad \lambda=(d-2/5)/b_0^2 .
\]
Then, uniformly for \(\lambda\) in each compact interval, as \(T\downarrow0\),
\[
 \beta\le\frac1{50}+\frac{15}8T+b_0^2 H(\lambda)+O(T^3),\qquad
 H(\lambda)=
 \begin{cases}
  3/40+\lambda/20,&\lambda\le-3/5,\\
  3/100-\lambda/40,&-3/5\le\lambda\le-2/5,\\
  1/40-3\lambda/80,&\lambda\ge-2/5 .
 \end{cases}
\]
Every value of \(\lambda\) is attained asymptotically by even-order **exactly regular simple graphs**. The sharp supremal coefficient of \(T^2\) over every regular graph, allowing its common degree to vary, is \(5625/128\), attained at \(\lambda=-3/5\). Requiring **exactly \(d=2/5\)** gives \(3125/128\). This differs from the unrestricted \(2875/64\) at the same mass. The finite constructions below also give the sharp lower examples for ordinary half-sized vertex sets.

In a second-order extremizing sequence with prescribed limiting \(\lambda\), the induced ordered edge density of its exceptional vertices is
\[
                    \min\{1,\max\{4/5,\ 2/5-\lambda\}\}+o(1).
\]
The linear coefficient \(15/8\) agrees in all these families. The degree condition performs its first separation at quadratic order.

## The degree identity for the unmarked template

The robust estimates (1)–(4) of [the second-order argument](Sharp-second-order-triangles.md) apply to every sequence with \(\beta\ge1/50+(15/8)T-C_0T^2\), for fixed \(C_0\); any lower sequence already satisfies the desired bound on a fixed compact \(\lambda\)-interval if \(C_0\) is chosen large enough. Use its partition \(U\cup B\), with \(b=\mu(B)=b_0+O(T^2)\), \(a=1-b\), five \(U\)-class masses \(a/5+O(T^2)\), and \(F_U,M_U,T_{UUU}=O(T^2)\). Write \(Z=\int_{B\times U} W\), \(E_B\) for the unordered edge mass within \(B\), and \(s=2E_B/b^2\).

The unmarked total degree satisfies \(ad=2E_{UU}+Z\). Here \(2E_{UU}=2a^2/5+O(T^2)\) and \(Z=2ab/5+O(T^2)\) by the neighbour estimates. Hence even without a prescribed degree at second order, \(d=2/5+O(T^2)\) on any such competitive sequence. Regularity also gives \(Z=bd-2E_B\). The template on \(U\) has ordered edge mass \(2a^2/5+O(T^4)\), since the linear terms in the five class deviations cancel. Subtracting from \(2E_{UU}=(1-2b)d+2E_B\) yields
\[
         F_U-M_U=\tfrac12(1-2b)(d-2/5)+E_B-b^2/5+O(T^4)
                 =\tfrac12(\lambda+s-2/5)b_0^2+O(T^3).       \tag{1}
\]
In particular additional exceptional edges force an authentic change in the original unmarked graph if its common degree is held fixed.

## Paying the correct sign for those changed edges

At \(q=1/2\), the ten unmarked selectors have limiting pair coefficients \(1/10\) on compatible pairs, \(3/10\) on distinct incompatible pairs and \(9/20\) on equal labels. All actual coefficients differ by \(O(T)\) at any of the physical mass adjustments used below. Write \(\Delta_U\) for the mean of their physical unmarked extra cost minus their missing cost. We claim
\[
 \Delta_U-\tfrac{15}8T_{UUU}
 \le-\tfrac3{40}(F_U-M_U)_+-\tfrac1{10}(M_U-F_U)_++O(T^3). \tag{2}
\]

For the positive net sign use the missing-edge wedge charge: each extra edge between different or equal labels has \(1/5+O(T)\) or \(2/5+O(T)\) in common unmarked template neighbours. A wedge with its other two edges actual yields a triangle having a unique extra edge. Missing-edge charges cost at most \(0.02M_U\) since the outside degree on \(U\) is at most \(0.01\). Writing \(F_d,F_s\) for the two kinds of extra edges gives the upper
\[
  -(3/40)F_d-(3/10)F_s-\bigl(1/10-(15/8)0.02\bigr)M_U+O(T^3),
\]
which is at most \(-(3/40)(F_U-M_U)+O(T^3)\).

For the negative net sign use regularity at *each* \(U\)-vertex. Its true degree inside \(U\) is at least \(d-b\), its template degree is \(2a/5+O(T^2)\), and its extra degree is at most \(0.01\). Consequently its missing unmarked degree is at most \(0.01+O(T)\). Each incompatible extra edge has at least \(1/5-0.02-O(T)\) genuine common unmarked template neighbours; each same-label edge has at least \(2/5-0.02-O(T)\). These actual triangles have a unique extra edge. Their charge dominates the entire respective nominal extra costs \(3/10\) and \(9/20\), since \((15/8)(1/5-0.02)>3/10\) and \((15/8)(2/5-0.02)>9/20\). This leaves at most \(-M_U/10+O(T^3)\), proving (2).

## Optimizing the amount of the exceptional block to select

Use the full marked block \(B\), \(b=125T/4+O(T^2)\), \(E_B=sb^2/2\), and \(\bar p=Z/(ba)=2/5+O(T)\). Since \(Z=bd-2E_B\) and \(d=2/5+O(T^2)\),
\[
              b(\bar p-2/5)=(2/5)b^2-2E_B+O(T^3).             \tag{3}
\]
Repeat the physical construction with either baseline marked occupancy \(x=0\) or \(x=1/2\), using the exact same physical fraction \(\theta(v)\) from the unrestricted proof to interpolate toward \(\mathbf1[\ell_\pi(\delta)<0]\). Its change of mean improvement is only \(O(T^3)\). Indeed \(J_x(\delta)-J_r(\delta)=(x-r)q\sum_j\delta_j\) by the ten-function definition. Here \(\sum_j\delta_j=d-\mu(N(v)\cap B)-2/5=O(T)\) at **every** marked vertex by regularity, and \(\int_B\theta=O(T^2)\). Thus the whole neighbour-variance correction is still paid at the claimed cubic error. Both baseline occupancies and the interpolation remain feasible, including the endpoint \(x=0\).

In the expansion before the stationary-square step, retain the unmarked surplus (2). At \(q=1/2\), the coefficient of the first variation \(b(\bar p-2/5)\) is \(x/2-3/10\), and its squared variation costs \(O(T^3)\). Substitution of (3) gives the following upper coefficient per \(b_0^2\), with error \(O(T)\):
\[
 -\tfrac2{25}+\tfrac3{20}s+(2/5-s/2)(x-x^2)
  -\tfrac3{80}(\lambda+s-2/5)_+-\tfrac1{20}(2/5-\lambda-s)_+ .
\]
Take the smaller over \(x=0,1/2\). Its first three terms become
\[
 g(s)=
 \begin{cases}-2/25+3s/20,&0\le s\le4/5,\\
               1/50+s/40,&4/5\le s\le1.
 \end{cases}
\]
The maximum over \(0\le s\le1\) of \(g(s)-(3/80)(\lambda+s-2/5)_+-(1/20)(2/5-\lambda-s)_+\) is the claimed \(H(\lambda)\). Below \(4/5\) both relevant slopes are positive; above \(4/5\) the slope is \(3/40\) before the sign switch and \(-1/80\) after it. The unique best \(s\) is the displayed clipped value. Its maximum over all \(\lambda\) is \(9/200\) at \(-3/5\). On a competitive sequence the earlier bound \(d=2/5+O(T^2)\) already bounds \(\lambda\), so this also proves the absolute regular upper coefficient. For \(\lambda=0\) the value is \(1/40\). Strict slopes away from the clipping point prove the density assertion at equality.

## Exact regular constructions

Fix any finite \(\lambda\). Use a small positive rational parameter \(t\) for the exceptional mass, rational \(\lambda_t=\lambda+O(t)\), and \(s_t=s_*(\lambda)+O(t)\) for its prescribed internal edge density, with \(0<s_t<1\). We can keep \(s_t=4/5\) at \(\lambda=0\). Put
\[
 a=1-t,\qquad d_t=2/5+\lambda_t t^2,\qquad
 p_t=(d_t-s_t t)/a,\qquad
 y_t=\frac{(1-2t)(d_t-2/5)+(s_t-2/5)t^2}{(2/5)a^2}.
\]
The five equal base classes have combined mass \(a\), and all exceptional-to-base pairs have edge value \(p_t\). At \(y_t\ge0\) keep the five compatible base pairs complete and give each of the five other distinct base pairs edge value \(y_t\). At \(y_t<0\) instead give each compatible pair edge value \(1+y_t\) and leave the other pairs empty. No within-class base edges are added. All these densities are in \([0,1]\) for small \(t\). The degree off and on the exceptional block is exactly \(d_t\), by its two defining equations. The total signed extra base mass is
\[
                  F_U-M_U=(a^2/5)y_t
                     =[(1-2t)\lambda_t+s_t-2/5]t^2/2.
\]

If the captured exceptional mass is \(h=xt\), \(0\le x\le1\), the base must supply \(1/2-h\). Its minimum uses two nonadjacent full classes and a third partial class adjacent to precisely one of them. To verify this, transfer mass between any two nonfull base classes: the quadratic on that line is concave, because their mutual edge coefficient is nonnegative and there are no within-class base edges. Thus it suffices to compare the endpoints. For all small \(t\), two adjacent full classes or a partial class adjacent to both independent full classes have a fixed positive cost gap at \(t=0\); this persists uniformly for all \(0\le h\le t\). The ten minimal base choices have the same cost by symmetry.

Put \(w=a/5,\ k=1/2-h\). With complete compatible pairs the baseline cost is \(w(k-2w)\). Adding incompatible pairs increases it by \(y_t(wk-w^2)=(3/10+O(t))F_U\). Decreasing compatible pairs reduces it by \((1/10+O(t))M_U\). Additional base triangles cost \((1/5+O(t))F_U+O(t^4)\) in triangle mass in the positive case, by summing the five choices of a distinct incompatible pair and its common compatible class. In the negative case the base stays triangle-free. Changes to triangle mass involving an exceptional vertex and the new or removed base pairs are \(O(t^3)\).

The remaining exact selected costs are \(p_t h(1/2-h)+s_t h^2/2\). The triangle mass involving the exceptional block is \(t a^2p_t^2/5 + a t^2s_t p_t^2/2+O(t^3)\). Here \(p_t=2/5+(2/5-s_t)t+O(t^2)\). Substitution gives, uniformly in \(x\), precisely the quadratic coefficient displayed above, with \(s=s_t,\lambda=\lambda_t\) and \(t^2\) in place of \(b_0^2\). Its minimum in \(x\) is attained at an endpoint or at \(1/2\) because it depends only on \(x-x^2\). We obtain \(\beta=1/50+(15/8)T+b_0^2 H(\lambda)+O(t^3)\), where \(b_0=t+O(t^2)\), and the measured detuning tends to \(\lambda\) with error \(O(t)\).

To realize the lower bound on actual finite regular simple graphs, take rational data as above and first split each of the six blocks into equal-mass cells according to a common denominator. Place the same even number \(N\) of vertices, indexed by \(\mathbb Z/N\), in each cell. Between each pair of different cells with prescribed rational density \(z\), use a uniformly chosen subset of \(zN\) cyclic differences. Each bipartite piece has exactly the requested constant row and column degrees. Within one cell of the exceptional block use a uniformly chosen symmetric subset of nonzero differences, of size \(s_tN\), omitting the involution \(N/2\). Taking sufficiently large even multiples \(N\) makes this even size possible because \(s_t<1\). Thus all physical degrees are identically \(d_t n\), including when \(d_t=2/5\) is required. Tagged fractions 0 or 1 between different cells are realized by empty or complete pairs.

At every nonzero Fourier character of \(\mathbb Z/N\) the sum of the selected phases has absolute value \(O(\sqrt{N\log N})\) with probability tending to one, by bounded sampling-without-replacement concentration and a union bound. For symmetric differences expose pairs and sum their cosines; excluding 0 and the involution changes the mean by \(O(1)\). The resulting circulant discrepancy from its constant density, normalized inside each cell pair, tends to zero by the Fourier norm bound. There are finitely many cell pairs for each fixed \(t\); choose \(N\) arbitrarily large so that the global cut, half-cost, triangle and \(1/n\) errors are \(o(t^3)\). These regular samples establish the lower statements, with no probabilistic variation in their degrees.

The cubic remainder after the sharp quadratic coefficient is necessary in both distinguished regular classes. For the free regular maximum take \(s_t=1-t^2\), no unmarked edits, and \(p_t=((2/5)(1-t)-s_t t)/(1-2t)\); the degrees match exactly and the minimizing capture is \(h=t/2\). Its cost coefficients in \(t,t^2,t^3\) are \(3/50,-21/200,-3/20\), while its triangle coefficients are \(4/125,-2/25,-37/750\). Beyond the optimal \(5625T^2/128\) this leaves the attained positive term \(5234375T^3/1024+O(T^4)\).

For exactly \(d=2/5\), take \(p_t=2/[5(1+t)]\), \(s_t=2p_t\), \(y_t=t^2/(1-t^2)\). Every captured \(h\in[0,t]\) gives the same cost after the optimal base selection: the quadratic coefficient is zero, and the linear one vanishes by exact regularity and complement symmetry of the half. Its selected-cost coefficients are \(3/50,-1/50,-1/50\), and the triangle coefficients are \(4/125,-3/125,-1/375\). Thus the attained cubic beyond \(3125T^2/128\) is \(703125T^3/1024+O(T^4)\). The same rational circulant construction with cut error \(o(t^4)\) realizes both assertions by genuine simple exactly regular graphs. These positive cubic coefficients are lower bounds at the next order.

This prescribed \(2/5\)-regular example also gives a closed finite-parameter curve. For the entire interval \(0\le t\le1/6\),
\[
 \beta(t)=\frac{1+4t+2t^2-2t^3}{50(1+t)},\qquad
 T(t)=\frac{12t+27t^2+8t^3-15t^4}{375(1+t)^3}.
\]
Indeed \((1/2-h)/(1-t)\in[2/5,3/5]\) for all \(0\le h\le t\). At a two-full-class endpoint the sum of all products between different classes is independent of their labels. Adding equal densities \(y_t<1\) to the incompatible pairs therefore preserves the ten balanced-base minimizers, even at either limit of the mass range. The numerator of \(\beta(t)-1/50-(15/8)T(t)-(3125/128)T(t)^2\), after clearing its positive denominator and dividing by \(t^3\), has seven strictly positive Bernstein coefficients on \([0,1/6]\), given in the exact replay. Thus the regular quadratic bound with zero remainder fails at every \(t\in(0,1/6]\), with exactly regular finite approximants at each fixed rational \(t\).

The same upper envelopes and sharp coefficients hold for regular graphons. Approximate a symmetric \(d\)-regular kernel by its averages on a partition into equal cells, along refining partitions in a representation on \([0,1]\). Every such step matrix retains exactly the common normalized row sum \(d\), and the approximants converge in \(L^1\). The polytope of symmetric entries in \([0,1]\) with all row sums equal has integer defining equations, so rational matrices are dense; if \(d=2/5\), require that rational row sum throughout. A vanishing mixture with the uniform density first arranges diagonal entries below one. Realize these rational matrices by the same circulant construction, with the common rational degree converging to \(d\); the choice of accuracy can be arbitrarily fine relative to \(T^3\) and the desired degree detuning. This extends the conclusions to kernels while preserving exact regularity in the finite approximations.

[Exact regular algebra and three profile segments](endpoint/verify_regular_second_order.mjs) · [Replay](endpoint/regular-second-order-replay.json).
