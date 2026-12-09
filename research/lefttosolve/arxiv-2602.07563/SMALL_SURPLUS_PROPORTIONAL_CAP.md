# A linear long-side threshold in a cap proportional to arbitrarily small surplus

There are absolute \(c,C,\beta_*>0\) such that for all \(m\ge n>k\ge2\) with \(\beta=(n-k)/n\le\beta_*\), the original full transform has no zero on
\[
               |u|<1,\qquad |1-u|\le c\beta,\qquad m\ge Ck .
\]
The linear coefficient is uniform even when \(\beta\) tends to zero with rank. The cap can be much larger than any inverse-rank cap, for example when \(n-k\) grows proportionally to \(k^{3/4}\). This result handles one part of the closing-surplus region; it does not connect across \(\beta\ll|1-u|\ll1\) at this linear threshold.

Put \(\tau=k/m,\delta=1-u,\ t=k\delta/(\beta-\delta)\). Decrease \(c\) and \(\tau\) as necessary by absolute factors, so that \(|t|/k\) is small. Use the exact common-cutoff and analytic coordinates of [the general nonsaturated theorem](UNIFORM_NONSATURATED_LINEAR_DISK.md), which give U rates \(t+e\), V rate \(\chi=1+g\), \(g=g_0(1+t/k)\), \(g_0=(1-\beta-\tau)/\beta\), and price \(\alpha=\alpha_0(1+t/k)\), \(\alpha_0=\tau(1-\beta)/\beta\). The mark \(q=1-\tau/u\) has modulus at most one. The new feature is that \(\chi_0=1+g_0=(1-\tau)/\beta\) is arbitrarily large. Here \(|\alpha|/\chi_0\le C\tau\), while \(\Re(\chi y)\ge c_1\chi_0 |y|\) on the entire sector \(|\arg y|\le\pi/3\).

## Charge each directed loss to its V endpoint

Ordinary U coordinates have density \(y e^{-(1-s)y}/(1-e^{-y})\) on \(0\le s\le1\), or a distinguished \(s=1\). V coordinates have density \(\chi y e^{-\chi y r}\) on \(r\ge0\). The marked one-label masses are \(1-d e^{-y}B_g(y)/(1-e^{-y})\) and \(1-d e^{-\chi y}\), \(d=1-q\), \(B_g(y)=(1-e^{-g y})/g\); they are within \(C\tau\) of one since \(|B_g(y)|\le C|y|\). Normalize the marks to obtain mass-one measures with uniformly bounded variation.

Let \(Y=\Re y,\ R=|y|\). In the stable tree bound divide every undirected pair loss into the two directed choices. A directed \(i\to j\) contributes at most \(R(r_j-s_i)_+\le Rr_j\), before multiplication by \(|\alpha|/k\). If \(h_j\) edges point into \(j\), integrating their product gives at most \(C^{h_j+1}h_j!/\chi_0^{h_j}\), since the V density has absolute rate of decay at least \(c_1\chi_0 R\). These estimates only use positive dominating densities; the U/V dependence of the mark is discarded using its bounded modulus.

At \(Y\ge1\), retain one actual oriented edge \(i\to j\) of the tree. In addition to its own loss the V integral at \(j\) carries \(h_j-1\) other factors. For an ordinary source \(i\), integrating \(s_i\) and \(r_j\) costs at most
\[
 \frac{C^{h_j+1}\chi_0 R^{h_j+2}e^{-Y}}{1-e^{-Y}}
       \int_0^\infty r^{h_j+1} e^{-(\Re(\chi y)-Y)r}dr
 \le C^{h_j+1}(h_j+1)!\,\chi_0^{-h_j-1} e^{-Y}.
\]
Indeed the U integral up to \(\min(r,1)\) of \(e^{Ys}(r-s)\) is at most \(r^2 e^{Yr}\), and \(\Re(\chi y)-Y\ge c_2\chi_0 R\) when \(\beta_*\) is sufficiently small. At a distinguished source \(s_i=1\), integrate \(r_j\ge1\), using half the decay for its tail and half for its \(h_j\)-th moment. The resulting extra factor \(\exp(-c_3\chi_0R)\le C e^{-Y}/\chi_0\) gives the same bound. Other incident incoming edges at site \(i\) charge its V variable, independent under the positive dominating product density. The distinguished target causes no change.

For a tree on \(l\) labels with undirected degrees \(D_i\), the factorial product, including the single retained edge cost, is at most \(l\prod_i D_i!\). There are at most \(2^{l-1}\) choices of orientations. The Prüfer degree enumeration gives
\[
 \sum_{\rm trees}\prod_i D_i!
   =(l-2)!\sum_{\substack{D_i\ge1\\\sum D_i=2l-2}}\prod_i D_i
   \le C^l(l-2)! ,
\]
by the coefficients of \((1-x)^{-2l}\). The Kruskal tree comparison applies since \(\Re(\alpha y)\ge0\). Multiplying by \(\binom{k-1}{l-1}\) choices containing a root label, one obtains a total rooted activity at most \((C\tau)^{l-1} C e^{-Y}/\chi_0\), \(l\ge2\). At smaller \(Y\) the same absolute estimate without the rare-edge factor follows by charging all edges to V heads. Consequently all deletion ratios for the conditional pair product \(\Psi\) are bounded away from zero on the sector, and \(|\log\Psi|\le C k\tau e^{-Y}/\chi_0\) for \(Y\ge1\).

## The physical saddle and bounded parameters

For large \(Y\) the analytic kernel \(G=\exp[-k e^{-y}D(y)]\) therefore satisfies
\[
 D(y)=(1-1/k)(1+d B_g(y))+d e^{-g y}/k
                           +O(\tau/\chi_0+ e^{-Y}),
\]
since \(|B_g(y)|\le C/\chi_0\). It has positive real part and modulus comparable to one, with arbitrarily small argument for large \(Y\), small \(\tau\), and large \(k\). The standard sector Cauchy disks give its first three derivative bounds \(O_j(Y^{-j})\). The initial real segment of the saddle has \(|G|\le(1-e^{-y})^{k-1}\exp[C |t|^2/k]\) because \((|\chi|/\Re\chi)^k\le\exp[C |t|^2/k]\) even for unbounded \(\chi_0\). Thus the complete [two-ray saddle proof](BALANCED_LINEAR_FULL_DISK.md) applies with real center \(L=\log(k/|t|)\) and constant amplitude scale, rather than \(1+\tau L\). The physical angular inequality still uses \(u=(k+(1-\beta)t)/(k+t)\). This proves cap nonvanishing for all \(|t|\ge T_0\) at a sufficiently small absolute upper bound on \(|t|/k\).

For bounded \(|t|\), use subsequences as \(k\to\infty\). If \(\beta\) stays bounded away from zero, then \(n/k\) stays in a compact subinterval of \((1,\infty)\), the side gap \(1-n/m\) stays positive uniformly (small \(\tau,\beta_*\)), and the [positive-gap profile](IMMIGRATION_FIRST_POLE_LIMIT.md) applies with bounded \(n\delta\). If \(\beta\to0\), take \(x=s/k\). Replace the complex V rate by the real \(\chi_0\) at \(o(1)\) error in bounded observables: the product likelihood has squared norm \((1+O(|t|^2/k^2))^k\) uniformly in \(\chi_0\). Under the real rate \(\chi_0\), conditional on the cutoff,
\[
 \mathbb E N=(k-1)x B_{g_0}(T)/(1-x)+x^{\chi_0},\qquad
 \mathbb E J_k\le \frac{kx}{1-x}\int_0^\infty(1-e^{-y})e^{-g_0 y}dy
              =\frac{kx}{(1-x)g_0(1+g_0)},
\]
where \(T=\log(1/x)\). The second bound follows from conditioning on U and discarding the factor \(1-p(y)\) in the mean integrand. Thus both the marked and price corrections tend to zero at fixed \(s>0\) since \(|\alpha|\le C\tau\chi_0\). Including the beta cutoff gives \(G(s/k,t)\to e^{-s}\), here writing the common-cutoff argument as \(x\).

For precision in regularization, when \(0<s\le1\), all three losses from one are \(O(s)\): for the complex V law compare absolute moments to the real rate \(\Re\chi\asymp\chi_0\) with total density factor \(\exp(C/k)\), and use the preceding two bounds also with that rate. The complex measure itself integrates to one. For \(s\ge1\) use \((1-s/k)^{k-1}\le e^{-s/2}\) and the bounded absolute V mass, taking the integrand zero at \(s\ge k\). The [regularized Mellin identity](BALANCED_FIRST_POLE_MELLIN_LIMIT.md) at this scaling implies \(R_k\to1\) along the sequence, uniformly for bounded physical \(t\) since \(\Re t\ge-O(1/k)\). This completes the uniform bounded-\(t\) case. Increase the long-side constant for the finitely many remaining ranks by the quadratic theorem.
