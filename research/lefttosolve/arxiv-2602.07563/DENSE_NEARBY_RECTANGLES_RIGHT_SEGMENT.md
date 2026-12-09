# Right-hand zero-free regions for rectangular shapes near two by two

There exist \(\eta>0\) and \(K\) such that for every \(k\ge K\) and every pair of positive integer dimensions with \(|m/k-2|,|n/k-2|\le\eta\), the physical transform is nonzero throughout
\[
 \{|u|\le1,\ \Re u\le320/1049\}\ \cup\
 \bigcup_{\pm}\{|u-(1\pm i\sqrt3)/2|\le2^{-14}\}.
\]
Here \(u=kz/(mn)\). Both dimensions and \(u\) may vary with \(k\). The constants are existential.

Use the [rectangular physical identity and stationarity proof](DENSE_NEARBY_RECTANGLES_PHYSICAL_LEFT.md), with \(h=k/(n-k)\), \(\tau=k/m\), \(\lambda=\tau h\), and \(v=(1+h)u\). It gives the full claimed left half-disk. On the remaining sets use the strictly verified estimates of the [balanced segment](dense-right/dense_right_physical_segment.md) and [two off-axis disks](dense-right/dense_right_physical_patch.md). The details below establish their openness in the physical rectangular parameters.

The boundary segment pressure is defined on a neighborhood of the full balanced spectral rectangle by the [contraction proof](dense-right/dense_right_pressure_continuation.md). On a fixed spatial coordinate each of the two preconditioned pressure maps is composed of continuous averages, products and inverses with denominators uniformly separated from zero. Replacing \(x\in[0,1/2]\) by \(x=\lambda r\), \(X= \tau+\lambda-x,\ Y=h-\lambda+y\) gives the rectangular map of the left proof. The balanced local balls have uniformly strict ball and derivative bounds. The finite rectangle cover also has a strict derivative bound below one on the entire common norm-four ball and local solutions strictly inside it. These bounds persist under small real aspect changes, retaining existence and uniqueness where neighboring cells meet. The physical boundary chord and arcs lie strictly within the open spectral neighborhood of this finite cover, including at the endpoints, after the scaling \(v=(1+h)u\). The same argument works on the finite chain of local balls joining the imaginary axis to each detached disk by their strict overlap and positive denominator margins. The disk radius used in that final test strictly exceeds \(2^{-13}\) in the balanced \(v\)-coordinate. The rectangular formulas \(J=Y/D,\ Z=Df/\lambda,\ \beta=\lambda/(YE)\) still give both exact first-variation cancellations by the preceding general-aspect proof.

For a straight complex time direction \(c\) put \(a=\Re c>0,\ q=|c|,\ X_{\max}=\tau+\lambda\). In the complementary integrating factor \(W=\exp\int(X_k-v)c\,dt\), each inverse \(W\) cancels the corresponding \(X_k\) contribution in the exterior. The remaining one-label factor at \(s\) has modulus bounded by
\[
 e^{\Re((v-h)c)s}\left(1+qX_{\max}\int_0^s e^{(X_{\max}a-\Re(vc))t}\,dt\right)
 \le (1+qX_{\max}s)\exp(s\max\{0,\Re((v-h)c),(X_{\max}-h)a\}).
\]
Consequently the scalar rate has exponential decay at least
\(\gamma=a-\max\{0,\Re((v-h)c),(X_{\max}-h)a\}\) up to the same polynomial Jacobian factors. At the reference shape this is the measured cone margin \(\min(a,\Re((2-v)c))\). Positivity is an open intersection of real half-planes in \(c\) and holds on the connecting rotation. The endpoint estimate at scale 16 and the strictly negative large-scale derivative persist. At the small end the physical exterior has the extra term \(-[h-\tau-\lambda]\int b A_k\); its possible growth is bounded by \(|h-\tau-\lambda|z\int|\beta|\) in the rate. The ODE bound at small scales changes continuously.

In the central argument the relative age \(q_1=\widehat J/J-1\) satisfies
\[
 q_1'=-(bX/J+\lambda b e)q_1+\lambda b(1/J-1)e ,
\]
where \(e=A_k-(1-r)\). The diagonal contribution after combining its integration-by-parts term with the physical exterior is \(\lambda\Re(b/J)e^2\). Thus the linear and quadratic envelopes, all scalar differentiations and the empirical Gaussian domination in the balanced central windows depend continuously on the aspect. Integral estimates on the one-bin tails use midpoint hazard \(\tau+\lambda/2\) and maximum error \(\lambda/2\), while the matched-pair decay coefficient is \(\lambda\). For two bins of empirical masses \(p_j\), the hazard range in each has length \(\lambda p_j\) and hence half-width \(\lambda p_j/2\). Cross and within-bin pair exponents inherit the same coefficient \(\lambda\). The bin entropies and occupation combinatorics stay the same. Each real-age component envelope and mass-interval upper bound therefore varies continuously, including zero masses by the endpoint conventions in the [bin estimate](dense-right/dense_right_tail_block_bound.md). Alternatively take the actual supremum over the compact mass simplex of its continuous entropy plus rate; any switch to the unconditional age bound remains a valid local bound. All bins and cutoff intervals in the accepted finite certificate have strict separation, and the extra linear exterior above has uniformly small cost on compact scales.

There is consequently a common closed aspect neighborhood with the two Gaussian inequalities and integrable remote tail gaps on every required boundary and patch. The joint scalar and empirical Gaussian proof is uniform on this enlarged compact parameter set. Its determinant homotopy, the common pressure branch and nonzero normalization give zero winding on the segment boundary for all sufficiently large \(k\). On each detached disk the limiting prefactor has a uniform positive modulus throughout, giving the same nonvanishing there. This proves the assertion.
