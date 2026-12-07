# A sharp local-density interval with small mean degree shortfall

For a finite triangle-free graph with positive vertex masses summing to one, write \(\beta_q\) for its minimum unordered edge energy on a fractional set of mass \(q\). Put \(L(q)=(5q-2)/25\).

**Theorem.** Suppose one can delete edges of total mass at most \(10^{-6}\) to obtain a graph homomorphic to \(C_5\). Then for every \(|q-1/2|\le1/12500\),
\[
                     \beta_q\le L(q).
\]
Equality at any one such \(q\) characterizes the balanced complete five-cycle, up to splitting twins. There is an absolute constant \(\kappa>0\) for which the same results hold for every triangle-free graph with \(\sum_v w_v(1/3-d(v))_+\le\kappa\), with no pointwise lower bound on the degrees.

In both versions, if \(\beta_q\ge L(q)-e\) and \(0\le e\le1/4000000\), there is an actual five-part partition for which the missing allowed edge mass is at most \(40e\), the extra edge mass outside the five-cycle is at most \(1200e/199\), and every class differs from \(1/5\) by at most \(425e\). Thus the total unordered edit mass is at most \(47e\). For uniform vertices one may choose \(\lfloor qn\rfloor\) vertices at the same \(L(q)n^2\) upper bound. Equality for the discrete minimum holds exactly for the balanced complete five-cycle blow-ups with \(qn\) integral. At \(q=1/2\) this requires \(10\mid n\).

## A sharp weighted vertex-cover inequality on the pentagon

For five nonnegative numbers \(z_i\), let \(E=\sum_i z_i z_{i+1}\), and let \(r=\sum z_i-\max_i(z_{i-1}+z_{i+1})\). Thus \(r\) is the minimum mass outside an independent pair. Then
\[
                         r^2\le\frac95 E .
\]
Equal positive numbers attain equality. To prove it, label a maximum independent pair \(u,v\) at sites 0 and 2, in cyclic order \((u,a,v,b,c)\). Reverse their order if needed so \(b\ge c\). The competing pairs give \(u\ge c,\ v\ge b,\ u+v\ge a+b\). Write \(u=c+U,\ v=b+V\). Then \(U,V\ge0\) and \(U+V\ge(a-c)_+\). Consequently
\[
 E=a(b+c)+b^2+c^2+bc+(a+c)U+(a+b)V
     \ \ge\ a(b+c)+b^2+c^2+bc+(a+c)(a-c)_+ .
\]
If \(l\ge m\ge s\) are the three numbers \(a,b,c\) in decreasing order, the last expression is \(l^2+m^2+lm+s(l+m)\). Here \(r=l+m+s\). After subtracting \(5r^2\) from nine times this bound one obtains
\(4l^2+4m^2-lm-s(l+m)-5s^2\ge 2(l-m)(2l+m)\ge0\).
This proves the inequality, including zero site weights.

## A partition with uniformly small degrees outside the template

Take \(b=99/10000000\), \(\xi=1/1000000\) and \(\theta=b+\xi=109/10000000\). First suppose \(\beta_{1/2}\ge1/50-b\) and that a deletion of cost at most \(\xi\) gives \(F\to C_5\). Its own half minimum is at least \(1/50-\theta\). In its five classes the [five-cycle stability estimates](Five-cycle-stability.md) give imbalance at most \(20\theta\) and allowed missing mass in \(G\) at most \(11\theta\). For these numerical constants it suffices to insert \(s\le20\theta/3\) in the exact bounds; the more conservative \(20\theta\) class bound also suffices in their missing-mass denominator. Outside edges in \(G\) have total mass at most \(\xi\).

Mark all vertices whose degree outside the template exceeds \(1/100\). Their total weight is at most \(200\xi\) by double counting edge ends. For each marked vertex take its five neighbour masses \(z_i\) in the *original* partition. Every product \(z_i z_{i+1}\) counts missing compatible edges since the graph is triangle-free. Therefore \(E\le11\theta\) in the pentagon inequality. Reassign this vertex to the unique label whose two permitted neighbouring classes form a maximum-weight independent pair. Ties can be resolved arbitrarily. All other labels stay fixed. Measured against old neighbour labels, each reassigned vertex now has outside degree at most \(\sqrt{99\theta/5}\). Changing the neighbour labels can add at most \(200\xi\) at any vertex. In the new partition, the outside degree at every vertex is less than \(3/200\), since
\[
     \max(1/100,\sqrt{99\theta/5})+200\xi<3/200 .
\]
The new class masses are in \([199/1000,201/1000]\), because \(20\theta+200\xi<1/1000\).

Let \(K\) be the corresponding complete five-cycle template, \(F_+\) the unordered mass of edges of \(G\) outside \(K\), and \(M\) the unordered mass of edges of \(K\) missing in \(G\). Every outside edge \(uv\) has at least \(199/1000\) common-neighbour mass in \(K\): its endpoint colours coincide or are distinct nonadjacent colours. For each such \(z\), at least one of \(uz,vz\) is missing from \(G\). Charge its product \(w_uw_vw_z\) to a missing edge. A missing edge \(xy\) can receive at most \(w_xw_y\) times the sum of the outside degrees of \(x,y\). Summing gives
\[
                          F_+\le\frac{30}{199}M .
\]
This argument works with real masses, allows exceptional vertices of arbitrarily small degree, and needs no bound on the size of a vertex cover of the outside edges.

## Ten selectors and strict loss on all imperfect templates

Use the ten directed cycle edges, uniformly. For \(i\to j\), select all of \(i\), all of the unique class \(k\) nonadjacent to both endpoints, and fraction \(\lambda_{ij}=(q-w_i-w_k)/w_j\) of \(j\). Throughout the stated \(q\)-range the mass bounds give \(12/25\le\lambda_{ij}\le13/25\). By [the ten-selector identity](Local-density-interval.md), the expected cost on \(K\) is
\[
                 L(q)+\tfrac1{10}z^\mathsf T(A-I)z\le L(q),
               \qquad z_i=w_i-1/5,
\]
where \(A\) is the cycle adjacency matrix. Each individual missing compatible edge receives coefficient at least \(2(12/25)/10=12/125\). An extra edge receives coefficient at most \(23/50\): any fixed colour has full coefficient one four times, partial coefficient at most \(13/25\) twice, and zero otherwise, so its expected squared coefficient is at most \([4+2(13/25)^2]/10<23/50\). Apply Cauchy–Schwarz to the two endpoint coefficients. It follows that
\[
 \beta_q(G)\le L(q)+\tfrac1{10}z^\mathsf T(A-I)z
              -\left(\frac{12}{125}-\frac{23}{50}\frac{30}{199}\right)M
           \le L(q)-M/40 .
\]
This already forces \(M=F_+=0\) and \(z=0\) at equality, since \(A-I\) is strictly negative definite on the zero-sum subspace. Conversely the balanced complete cycle has cost exactly \(L(q)\) throughout \([2/5,3/5]\), by reducing a minimum to two full classes and one partial class.

For the claimed linear estimate on class masses, write \(h=e+F_+\). The cost of each selector in \(K\) is at least \(L(q)-h\), as adding all extra edges to \(K\) raises any cost by at most \(F_+\). The ten costs average at most \(L(q)\), so each is at most \(L(q)+9h\). For the two orientations out of a fixed class \(i\), their complete costs differ in absolute value by exactly \(w_i|w_{i+2}-w_{i-2}|\). This compares every pair of consecutive class sizes. Hence adjacent differences are at most \(10h/(199/1000)\), and the distance to the mean is at most \(6/5\) times that number, by averaging the five cycle distances from a fixed site. Since \(h\le(1+1200/199)e\), the result is less than \(425e\) for positive \(e\).

## Applying the near-half premise and obtaining the mean-shortfall theorem

If \(\beta_{1/2}<1/50-b\), use the degree-free transport argument from [the local-density proof](Local-density-interval.md). For \(d=|q-1/2|\le1/12500\) the gap from \(L(q)\) is bounded below on the left by \(b(1-2d)^2-3d/25-2d^2/25\) and on the right by \(b(1-11d)-3d/25-d^2/2\) when \(\beta_{1/2}>0\). Both are strictly greater than \(1/4000000\) at the largest \(d\), hence throughout the interval. If the half minimum is zero, extending a zero-cost half gives cost at most \(d/2+d^2/2\) on the right and zero on the left, which is also strictly below \(L(q)-1/4000000\). This handles the sparse branch and shows that the inverse hypotheses at \(q\) always imply the near-half premise used above.

For mean degree shortfall take \(\kappa=\eta(b,\xi)\) from [the compactness and honest-colour rounding theorem](Below-one-third.md). Its deletion statement applies to arbitrary finite weights. Every graph in the near-half branch thus satisfies the explicit \(10^{-6}\) deletion premise. This proves the weighted claim. Two-coordinate transfer rounds down to \(\lfloor qn\rfloor\) whole vertices without increasing cost. At equality the weighted theorem forces a complete balanced five-cycle with parts of size \(p=n/5\). Its discrete minimum for \(2p\le k=\lfloor qn\rfloor\le3p\) is \(p(k-2p)\), by the same full-class transfer, so equality at the unrounded bound occurs exactly when \(qn\) is an integer.

[Original arithmetic and physical-graph checks](verify_edit_local_density.mjs) · [Replay output](edit-local-density-replay.json). [Independent half-equality proof by matching](Mean-deficiency-equality.md).
