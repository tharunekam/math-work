# An average-degree neighbourhood of the regular cyclic threshold

Let \(G\) be a maximal triangle-free graph admitting a homomorphism to some \(C_k\). If its minimum degree is at least \(n/3\) and its average degree is at most \((1/3+1/20000)n\), it has a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(399n^2/20000\) edges. The result also holds on a real probability weighting on an exact ordered graph of full six-cycle columns and singleton columns under the same occupied-degree and mean-degree hypotheses. The [saturation theorem](One-full-column-and-saturation.md) gives such a representation in the finite maximal case. The [regular theorem](Regular-cyclic-sparse-halves.md) treats zero degree surplus more sharply.

Write \(\rho\) for the normalized average degree, \(D=\rho-1/3\), and \(a=\sqrt{D}\). All full-column rows have degree exactly \(1/3\), since the sum of the six row degrees is two. The two opposite site capacities are equal. A singleton of phase \(j\) and mass \(w\) has surplus \(\sigma=\deg(j)-1/3\ge0\). Thus \(\sum w\sigma=D\), summed over singleton occurrences. Let \(d_i=V_i-L_i+L_{i+1}-1/3\) as in the regular proof. At this singleton \(d_{j+1}=\sigma\), which stays fixed while \(d\) travels in direction \(u_j=e_{j-1}-e_j\) a distance \(w\|u_j\|\). At a full column \(d\) simply changes sign. All indices are read modulo three.

## Finding a nearly balanced cut

A cut is allowed at every column boundary and within any singleton mass, since that singleton can be split into two consecutive twin sites. There is an allowed cut with \(\|d\|_2\le3a/2\). This is immediate if a cut already gives zero. Otherwise follow the direction of \(d\) as a point of the real projective line of the plane \(\sum d_i=0\). A full-column reflection fixes that direction. After a circuit its direction is cyclically permuted, a rotation of \(120\) degrees, whose distance on the projective line is \(\pi/3\). Along a singleton the absolute angular velocity per unit of processed mass equals \(\sqrt3\,\sigma/\|d\|_2^2\). Indeed the oriented area magnitude of \(d,u_j\) on this plane is \(\sqrt3\,|d_{j+1}|\), by their ordinary cross product. Thus, if \(r\) is the least norm at an allowed cut,
\[
              \pi/3 \ \le\ \int |d\theta|
                        \ \le\ \sqrt3\,D/r^2 .
\]
Since \(3\sqrt3/\pi<9/4\), this gives the asserted cut. This argument includes circuits made entirely of full columns: if all deviations were nonzero the projective path would be constant, contradicting its rotated endpoints.

Use the cut just found as initial cut. Its new phase totals are \(1/3+d_i\), up to a common cyclic naming. Choose real constants \(b_i\) with \(b_{i+1}-b_i=V_i-1/3\), centered by \(\max b_i+\min b_i=0\). Since on three indices every pair is consecutive in some cyclic direction, \(|b_i|\le3a/4\). Write \(X_i=L_i+b_i\). At every boundary \(d_i=X_{i+1}-X_i\). Every full has a common midpoint \(t=X_i+m_i/2\) across its three phases. A singleton \(j\) now has \(\sigma=X_{j-1}-X_{j+1}\).

At every allowed cut put \(h=\min_i |d_i|\). A full preserves \(h\). During a singleton step \(h\le\sigma\), and \(h\) is a 1-Lipschitz function of the processed mass. Thus the net increase in \(h^2\) on any such interval is at most \(2w\sigma\). Starting from the chosen cut gives
\[
                        h^2\le (3a/2)^2+2D,\qquad h\le21a/10 .
\]
This controls the smaller spacing between the three shifted cumulative totals throughout the circuit.

## The prefix identity with degree surplus

Let \(S_i\) be the sum of \(w\sigma\) over the processed singleton mass of phase \(i\), including fractions of the current singleton. Put
\[
  P_j(X)=-\frac12(X_j-X_{j-1})(X_j-X_{j+1}).
\]
Let \(E_j\) be the cost of all of phase \(j-1\) and the processed prefix of phase \(j\). At each allowed cut one has the exact formula
\[
 E_j=\frac{X_j^2-b_j^2}{2}+P_j(X)-P_j(b)
       +\frac{S_j-S_{j+1}+S_{j-1}}{2}
       -b_{j-1}L_j .
\]
For a singleton \(j\) the selected degree into phase \(j-1\) is \(X_{j-1}-b_{j-1}\). Direct substitution of its change in \(X_j\) gives the \(+w\sigma/2\) correction. A singleton \(j+1\) increases \(P_j\) by \(w\sigma/2\) and a singleton \(j-1\) decreases \(P_j\) by \(w\sigma/2\), with no direct cost in either case. A full reflects all \(X_i\) through their common midpoint, leaves \(P_j\) unchanged, and sends cost \((t-b_{j-1})m_j\) into phase \(j\). This proves the identity. If the prefix ends \(y\) into a full-column phase of mass \(m_j\), use \(P_j,S_i\) just before that column and add \(y(m_j-y)/2\) to the right side, with \(X_j,L_j\) themselves evaluated at the stopping point.

## Exact targets and the possible full-column crossings

If a full has mass at least \(1/2\), use the [heavy-column theorem](Arbitrary-heavy-six-cycle.md). If \(\alpha\ge41/100\), Razborov's bound is at most \(369/20000\), or there is an independent half. Suppose \(\alpha\le41/100\) and all full masses are at most \(1/2\). At each allowed cut its three phase classes have independent masses \(1/3+d_i\). Consequently \(|d_i|=|X_{i+1}-X_i|\le23/150\), since \(1-2\alpha\le1/3+d_i\le\alpha\). Cuts just before and after a full give \(|m_i-m_j|\le23/150\) for every pair of its phase masses. In particular every one of these masses is at most \(121/450\), using their sum at most \(1/2\).

For each \(j\) select all of phase \(j-1\) and stop phase \(j\) exactly at shifted coordinate
\[
                     x_j=1/6+b_{j-1}.
\]
The mass selected is \(V_{j-1}+x_j-b_j=1/2\). These prefixes exist, since \(V_i\le\alpha\le41/100\) and \(V_{j-1}+V_j=1-V_{j+1}>1/2\). Their target spread \(B=\max_jx_j-\min_jx_j\) is at most \(3\sqrt D/2\). The terms in the prefix identity involving only \(L_j,X_j,b\) simplify exactly:
\[
 \frac{x_j^2-b_j^2}{2}-b_{j-1}(x_j-b_j)
       =\frac1{72}-\frac{(b_j-b_{j-1})^2}{2}.
\]
Thus each candidate costs at most \(1/72+13D/8+F_j\). Here \(-P_j(b)\le B^2/2\le9D/8\) and the signed surplus term is at most \(D/2\). If its prefix ends at an allowed cut then \(F_j=P_j(X)\le(23/150)^2/8\): a positive value requires \(X_j\) to lie between the other two coordinates, whose distance is at most \(23/150\).

It remains to consider three interior crossings in full columns. At a crossing in phase \(j\) with other masses \(v,w\), current mass \(u=m_j\), and common centre \(t\), direct substitution of the pre-column values \(X_i=t-m_i/2\) gives
\[
                  F_j=\frac{u(v+w)-vw-4(x_j-t)^2}{8}.
\]
The centres strictly increase along the word, and every phase interval of mass \(u\) in a full column is centered at its \(t\).

* If all three crossings occur in one full, use its smallest phase mass \(u\le1/6\). Its pre-column potential is nonpositive, so \(F_j\le1/288\).
* If two full columns contain the three crossings, consider the column containing just one, with masses \(u,v,w\) relabelled so \(v\ge w\) and \(u\) is the crossing phase. The two other phases both cross in the same earlier or later full. Hence \(2|x_j-t|\ge(v-2B)_+\). For example, when the other two cross later, their targets lie at or above the respective upper endpoints \(t+v/2,t+w/2\). Each target differs from \(x_j\) by at most \(B\). The reverse case uses the lower endpoints. Since \(v^2-(v-2B)_+^2\le4vB\),
\[
               F_j\le (u-v)(v+w)/8+vB/2.
\]
If \(e=u-v>0\), then \(v+w\le2(p-e)/3\) for column total \(p=u+v+w\le1/2\). We have \(e\le23/150\), so \(e(v+w)/8\le299/67500\). The same upper bound holds for \(e\le0\). The other term is at most \(121B/900\).
* If three different columns contain the three crossings, use the middle column. Let \(v\) be the mass there in the phase crossing earlier, and \(w\) the mass in the phase crossing later. Their target gap is at least \((v+w)/2\), because the earlier target is at or below \(t-v/2\) and the later target is at or above \(t+w/2\). Hence \(v+w\le2B\), and the displayed formula gives \(F_j\le uB/4\le B/8\).

For \(D\le1/20000\), \(B<3/280\), and all four estimates give a true half of cost at most
\[
 \frac1{72}+\frac{13}{160000}
 +\max\left\{\frac{(23/150)^2}{8},\
                 \frac1{288},\
                 \frac{299}{67500}+\frac{121}{900}\frac3{280},\
                 \frac3{2240}\right\}
 <\frac{399}{20000}.
\]
For \(D=0\) the cut with zero deviation is provided by the projective argument; its prefix formula specializes to the exact regular one. The overall theorem includes equality with the separate heavy-column cap. Finite halves round by two-coordinate transfers.

In particular, any counterexample in the cyclic family at the closed minimum-degree threshold must have normalized average degree strictly above \(1/3+1/20000\). The projective-cut argument does not assume regularity, a bound on the number of full columns, or fractional matchings among the external phases.

The independent exact integer replayer `verify_near_regular_cyclic.mjs` rebuilds full-cycle and partial-site graphs from literal cyclic differences. It includes two hundred genuinely nonregular examples with no balanced cut, checks the projective cut inequality and all prefix identities, and verifies the endpoint comparisons.
