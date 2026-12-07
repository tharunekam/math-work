# The sharp second-order sparse-half coefficient under a degree floor

Take a finite weighted graph of total mass one, with unordered triangle mass \(T\), minimum fractional half-edge mass \(\beta\), and degree \(d(v)\). Set \(b_0=125T/4\) and
\[
 d_*=2/5+\lambda b_0^2,\qquad D_\lambda=\int(d_*-d(v))_+\,d\mu(v).
\]
For \(T\downarrow0\), uniformly for \(\lambda\) in a compact interval and \(D_\lambda=O(T^2)\), one has
\[
 \beta\le \frac1{50}+\frac{15}8T+
 \min\left\{\frac9{200}b_0^2+\frac{D_\lambda}{20},\
      \left(\frac3{100}-\frac{\lambda}{40}\right)b_0^2+\frac{D_\lambda}{40},\
      \left(\frac1{40}-\frac{3\lambda}{80}\right)b_0^2+\frac{3D_\lambda}{80}
      \right\}+O(T^3).                                           \tag{1}
\]
In particular the sharp second-order coefficient per \(b_0^2\) under \(\min d(v)\ge d_*\), or under the weaker \(D_\lambda=o(T^2)\) at the level of the limiting coefficient, is
\[
 \begin{cases}
  9/200,& \lambda\le-3/5,\\
  3/100-\lambda/40,& -3/5\le\lambda\le-2/5,\\
  1/40-3\lambda/80,&\lambda\ge-2/5 .
 \end{cases}
\]
At minimum degree \(2n/5\) the exact coefficient per \(T^2\) is \(3125/128\). The [exactly regular lower examples](Regular-second-order-triangles.md) attain the bound despite the entire spread of degrees being free in the upper theorem. In the finite physical statement one can take an even number of vertices and ordinary halves. Formula (1) also quantifies the effect of a nonzero shortfall of order \(T^2\); its positive-shortfall terms are upper bounds.

## The second-order partition and its degree accounts

For the upper bound it suffices to treat \(\beta\ge1/50+(15/8)T-C T^2\), choosing \(C\) large on the fixed compact range. A shortfall of order \(T^2\) under \(d_*\to2/5\) implies at most the required one-third shortfall for all small \(T\). Estimates (1)–(4) of the [unrestricted physical second-order proof](Sharp-second-order-triangles.md) thus give an exceptional set \(B\) of mass \(b=b_0+O(T^2)\), five remaining classes \(U_j\) of mass \((1-b)/5+O(T^2)\), and actual unmarked extra/missing masses \(F,M=O(T^2)\). The unmarked triangle mass is \(O(T^2)\). Actual cross adjacency on \(B\times U\) is within \(O(T^2)\) in cut norm of the constant \(2/5\). The integrated distance of the five unmarked neighbor masses from \(2/25\) on \(B\) is \(O(T^2)\).

Write \(a=1-b\), \(Z=\int_{B\times U}W=ab\bar p\), \(s=2E_B/b^2\) and \(k=(\bar p-2/5)/b\). The cross estimate makes \(k=O(1)\); \(0\le s\le1\). Two signed degree surpluses and the net unmarked edit are
\[
 l_U=b^{-2}\int_U(d(v)-2/5),\qquad l_B=b^{-2}\int_B(d(v)-2/5),\qquad z=(F-M)/b^2 .
\]
Integrate the actual degrees over each block. The balanced template on \(U\) has ordered edge density \(2a^2/5+O(T^4)\), including the cancellation of the linear terms in the five class errors. The actual ordered mass differs by \(2(F-M)\). The \(B\)-internal ordered mass is \(s b^2\). Using \(a+b=1\) yields
\[
                         l_U=k+2z+O(T),\qquad l_B=k+s-2/5+O(T).   \tag{2}
\]
Split \(D_\lambda=D_U+D_B\) into the two integrals over \(U,B\). The degree floor with this budget gives
\[
 b^2 l_U\ge\lambda b_0^2-O(T^3)-D_U,\qquad
 b^2 l_B\ge-O(T^3)-D_B.                                         \tag{3}
\]
These use only one-sided information on original physical degrees.

## A tilted neighbor inequality for arbitrary marked degrees

The degree surplus can be charged without requiring every marked vertex to have degree exactly \(2/5\). For \(z_i=\mu(N(v)\cap U_i)\) put \(\delta_i=z_i-2/25\), \(E(\delta)=\sum_i\delta_i\delta_{i+2}\), \(\ell_{i,d}(\delta)=\delta_i+\delta_{i+d}+\delta_{i+2d}/2\). Define \(J_c\) by averaging \(c(\ell_{i,d})_++(1-c)(-\ell_{i,d})_+\) over the ten choices. For every \(1/2\le c\le3/5\) and every vector \(0\le z_i\le1/5\),
\[
                         J_c(\delta)+(15/8)E(\delta)\ge0.         \tag{4}
\]
This larger range of baseline occupancies will absorb the independent \(U\)- and \(B\)-degree terms in (2).

Here is a direct exact verification. With \(y_i=5z_i\), let \(G(y)\) be the full five-coordinate hinge polynomial at \(u=1/2\) from the [sharp tangent proof](Sharp-triangle-supersaturation-mass.md). It equals 250 times the left side of (4) for \(c=3/5\). Since \(J_c-J_{3/5}=(c-3/5)\sum\delta_i/2\), the general test is \(G(y)-\tau(\sum y_i-2)\ge0\), with \(\tau=25(3/5-c)\). It suffices by linearity to treat \(\tau=0,5/2\). The verifier independently repeats the intermediate case \(\tau=15/8\).

In the central box \(|y_i-2/5|\le1/20\), put \(h=y-(2/5)\mathbf1\). The linear and hinge terms of the tilted expression have coefficients \(3-\tau/5\) and \(2+\tau/5\) on positive and negative \(\ell(h)\), because \(\sum_{i,d}\ell_{i,d}(h)=5\sum h_i\). Both coefficients are at least two. The exact ten-row norm bound is \(\sum|\ell(h)|\ge(5/8)\|h\|_1\); the quadratic loss is at most \((75/4)(1/20)\|h\|_1\). In a box of radius \(1/16\) about a complete two-neighbor vector, the nominal-occupancy linear lower bound has inward coefficient at least \(15/4\) before the tilt. Subtracting the tilt costs at most \(5/2\) per unit \(L^1\) displacement and the quadratic loss is at most \((75/4)(1/16)\); their sum is strictly less than \(15/4\).

On the remaining part of the five-cube the supplied binary subdivision checks midpoint supporting affine bounds for every hinge and subtracts the entire quadratic error \(30\sum r_i r_{i+2}\) for the scaled expression \(8(G-\tau(\sum y_i-2))/5\). The \(5/2\) tilt required 12,071 boxes, maximum depth 32, and the \(15/8\) tilt required 12,267. Every terminal box was discharged with a positive gap or by one of the preceding two analytic bounds. All integer products and the final comparison fit exactly in the safe integer range. The 1,325 signed-cone rays of the norm bound were reverified independently.

## Three physical selector prices

Draw an occupancy \(X\in[0,1]\), independently of the ten nominal base selectors; write \(c=\mathbb E X\), \(n=\mathbb E X^2\). Start with the same \(X\) at all marked vertices. For \(1/2\le c\le3/5\), (4) allows the physical variance correction with \(\theta=[-(15/8)E(\delta)]_+/J_c(\delta)\), defined to be zero if its denominator vanishes. The ten-row norm bound implies \(\theta\le C\|\delta\|_1\) and \(0\le\theta\le1\). For each realization replace \(X\) at each marked vertex by \(X+\theta(\mathbf1[\ell<0]-X)\) and restore mass exactly on its unmarked pivot. The nominal expected improvement uses \(\mathbb E J_X=J_c\) exactly. The integrated adjusted mass is \(O(T^2)\), so the pivot, cross and other marked error terms remain \(O(T^3)\) as in the unrestricted proof. This pays the full negative neighbor variance even for marked vertices of quite different degrees.

The expected unmarked discrepancy, after subtracting \((15/8)T_{UUU}\), is at most \(-\eta(F-M)+O(T^3)\) for every \(0\le\eta\le3/40\). Indeed the wedge charge from the [regular proof](Regular-second-order-triangles.md), in the paragraph which uses the missing-edge charge alone, bounds it by
\(-3F_{\rm distinct}/40-3F_{\rm same}/10-M/16+O(T^3)\). This part uses only the uniform unmarked outside-degree bound \(1/100\), which is already part of the physical partition. It holds without a degree hypothesis.

Expand the actual costs as in the unrestricted argument. The template term is \(a(1/2-Xb)/5-2a^2/25\), the cross term is \(X(1/2-Xb)b\bar p\) and the internal one is \(X^2 s b^2/2\). The variance-corrected triangles involving one or two marked vertices contribute \(ba^2\bar p^2/5+(2/5)^2 a s b^2/2\), with the integrated variance paid as above. Therefore, uniformly in the stated parameters,
\[
 \frac{\beta-1/50-(15/8)T}{b^2}
 \le \frac1{25}+\frac c5-\frac{2n}{5}
      +(n-3/10)\frac s2+(c/2-3/10)k-\eta z+O(T).               \tag{5}
\]
Each of the following three choices is physically realizable.

| Occupancy law | \(\eta\) | Right side of (5), through constant order |
|---|---:|---|
| \(X=1/2\) | \(0\) | \(1/50+s/40-l_B/20\le9/200-l_B/20\) |
| \(X=1/2\) | \(1/20\) | \(3/100-(l_U+l_B)/40\) |
| \(X=4/7\) with probability \(147/160\), otherwise \(0\) | \(3/40\) | \(1/40-3l_U/80\) |

In the third row the two moments are \(21/40\) and \(3/10\); the unknown internal density cancels. Substitute (3) in the three rows, then \(b^2=b_0^2+O(T^3)\). The resulting losses in the first and third rows involve just \(D_B/20\) and \(3D_U/80\), respectively. Replacing each by the bound with the full \(D_\lambda\) gives (1).

For sharpness set \(\lambda'=\max(\lambda,-3/5)\) and use the finite exactly regular constructions with detuning \(\lambda'\). Their normalized coefficients equal the minimum of the three planes in (1). To enforce the stated degree floor at the *measured* \(b_0\), increase the construction's parameter \(\lambda'\) by \(C t\) if needed, where \(t\) is its exceptional mass. The construction has \(b_0=t+O(t^2)\) uniformly on a slightly enlarged compact parameter interval, so a fixed \(C\) suffices, allowing arbitrarily small sampling error for each \(t\). Its sharp coefficient changes by \(O(t)\). At the specific floor \(2/5\) take the original exactly \(2/5\)-regular realization directly. This proves sharpness for the one-sided degree condition and the small-total-shortfall class.

[Exact tilted hinges, degree identities and three dual rows](endpoint/verify_minimum_degree_second_order.mjs) · [Replay](endpoint/minimum-degree-second-order-replay.json).
