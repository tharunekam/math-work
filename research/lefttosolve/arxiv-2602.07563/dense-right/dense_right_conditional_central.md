# A two-real-parameter sufficient condition at the physical center

Use a constant reference density in each of two bins as in dense_right_conditional_age.md, with split \(c\) and first-bin mass \(q\). Fix a direction \((x,y)\) with \(\max(|x|,|y|)=1\). Along the segment \(z=1+s x,\ q=c+s y\) let \(H(s)\) be the histogram action including its entropy, and let \(\psi_s\) be its spatial first-variation field inside each bin. At zero, \(H(0)=H_*,H'(0)=0,\ \psi'_0=0\) by exact saddle stationarity. Suppose uniformly for \(0\le t\le s\le s_0\) and all these real directions that, for constants \(c_0<1\) and \(g>0\),
\[
 C(s)<c_0,\qquad
 \tfrac12\sup_{t\le s} H''(t)+
 \frac{\sup_{t\le s}\int W(s)|\partial_t\psi'_t|^2}
      {4(c_0-C(s))}\le-g .
\]
Here \(C,W\) are the conditional quantities of the preceding note and \(W(s)\) is deliberately held at the terminal mass in the derivative norm. Taylor's formula and Minkowski bound \(H(s)-H_*+M(s)^2/[4(c_0-C(s))]\le -g s^2\). Consequently for every real probability measure of that mass,
\[
 B_v(z,\mu)-D(\mu\|dr)\le H_*-g s^2-(1-c_0)D(\mu\|p_qdr).
\]
This follows from \(D(\mu\|p_qdr)\ge\xi^2\) followed by completing the square, retaining the unused entropy. The inequality is strict also at zero direction scale for every nonuniform measure, since the histogram there is uniform. The second-order limit along smooth real density perturbations yields the Cameron–Martin gap of dense_right_entropy_lift.md: the second variation of within-bin relative entropy gives half the squared derivative norm after removing the two bin means, while the remaining bin-mean mode is bounded by a constant times \(y^2\). Scalar curvature is controlled by \(x^2\). Smooth directions are dense in the Dirichlet norm. Thus a verified central conditional test supplies both the local joint Gaussian and the full real variational estimates there.

A direct finite-sample argument is also available. For bin mass \(q\) in a fixed neighborhood of \(c\), its compensation factor \(\binom{k}{kq}q^{kq}(1-q)^{k(1-q)}\) is at most \(K k^{-1/2}\) by the uniform Stirling bounds. At fixed mass the conditional centered integral is bounded by \(K k^{-1/2}\exp[kH_*-g k\max(|z-1|^2,|q-c|^2)]\), using the uniform moment at \(c_0<1\) of the two independent conditional Anderson–Darling statistics. Summing and integrating over the two center coordinates produces the expected scalar \(k^{-1/2}\) scale and controls their Gaussian tails. The functional variational theorem gives the same conclusion without this direct count.

For reproducible derivative bounds fix \(F\) to be the linear coordinate in each bin. Then \(\dot A=-y F\) in the first bin and \(-y(1-F)\) in the second, \(\dot X=\dot A/2\), \(\dot p=y/c\) or \(-y/(1-c)\). Write \(b=z\beta,\ a=b(X-v),\ a'=x\beta(X-v)+b\dot X\). Spatial equations for \(K=\partial_sJ,L=\partial_s^2J\), initially zero, are
\[
 K_r=-aK+x\beta[X-(X-v)J]+b\dot X(1-J),\qquad
 L_r=-aL-2a'K+2x\beta\dot X(1-J).
\]
Differentiate \(Z_r=a Z-p/J\) with terminal zero to obtain \(\dot Z_r=a\dot Z+a'Z-\dot p/J+pK/J^2\). Direct substitution gives
\[
 H''=-x^2/z^2-y^2/[q(1-q)]
 +\int 2\dot p\Re(K/J)+p\Re[L/J-(K/J)^2]
 -\int (\Re\beta)[x\dot A(1-2A)-z\dot A^2].
\]
The derivative of \(\psi'_s\) follows from the displayed field of the conditional age note; both \(\beta'/\beta\) and the spatial derivative of \(\log p\) drop out. This result is a sufficient test and does not assert its inequalities on any unchecked spectral cell.
