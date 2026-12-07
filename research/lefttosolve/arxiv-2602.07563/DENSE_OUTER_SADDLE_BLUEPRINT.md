# A single scaled quantile contour for the physical balanced integral — proof blueprint

This is an unfinished reduction. No physical zero-free region follows until the simultaneous inequalities at the end are certified.

Write \(\beta(r)=t_*'(r/2)/2,\ T_*=\int_0^1\beta\), for the verified conditional saddle at \(v=2u\). Use the straight outer time ray \(T=zT_*\), \(z>0\), and the curved inner label contour with time differential \(b(r)dr=z\beta(r)dr,\ 0\le r\le1\). For a positive trial density \(\pi\), let \(A(r)=\int_r^1\pi,\ X=(1+A)/2\). For a real iid sample from \(\pi\), denote its tails and measure by \(A_k,\pi_k\), and set \(e=A_k-A,\ d=\|e\|_\infty\). Let \(J,\widehat J\) solve \(J'=b[X-(X-v)J], J(0)=1\), for \(X\) and \(\widehat X=(1+A_k)/2\), respectively. The exact modulus of the scaled integrand, relative to iid \(\pi\), has log divided by \(k\)
\[
 -\Re(zT_*)+\int\log|b\widehat J/\pi|\,d\pi_k
       -\tfrac12\int\Re b\, A_k(1-A_k)\,dr.
\]
This follows by ordered-simplex continuation of the independent-gap identity, including the scalar product Jacobian. Let \(H\) be this expression with \(\pi_k\to\pi,\ A_k\to A,\ \widehat J\to J\).

Assume \(\inf |J|>0\). Set \(\rho(r)=\min_{a\in[1/2,1]}\Re[(a-v)b(r)]\), \(K(r,s)=\exp(-\int_s^r\rho)\),
\[
 B(r)=\tfrac12\int_0^r K(r,s)|b(s)(1-J(s))|\,ds,\qquad
 D(r)=\tfrac12\int_0^r K(r,s)|b(s)|B(s)\,ds.
\]
Let \(S'=-(X-v)bS+b e(1-J)/2,\ S(0)=0\). Variation of constants gives \(|\widehat J-J|\le Bd,\ |\widehat J-J-S|\le Dd^2\). Therefore
\[
 \log|\widehat J|\le\log|J|+\Re(S/J)+[D/|J|+B^2/(2|J|^2)]d^2.
\]
When integrated against \(\pi_k-\pi\) the linear term is estimated by parts using
\[
 (S/J)'=b e(1-J)/(2J)-bX S/J^2 .
\]
With \(Z(r)=\int_r^1 e^{-\int_r^s (X-v)b}\,\pi(s)/J(s)\,ds\), define the residual field
\[
 \psi(r)=\log|b(r)J(r)/\pi(r)|
     +\tfrac12\int_0^r\{\Re[b(1-J)Z]-(\Re b)(1-2A)\}\,ds .
\]
The terms linear in the sample now equal \(\int\psi\,d(\pi_k-\pi)\), with absolute value at most \(M d,\ M=\int|\psi'|\). The total quadratic upper bound is \(C d^2\), where
\[
 C=\tfrac12\int(\Re b)_+
 +\tfrac12\int [\Re(b(1-J)/J)]_+
 +\int |b|X B/|J|^2
 +\sup_r[D/|J|+B^2/(2|J|^2)].
\]
Thus whenever \(C<2\), the DKW inequality gives an upper exponential rate at most \(H+M^2/[4(2-C)]\). A strict slack in the Gaussian exponent supplies a uniform integrable bound. At \(z=1,\pi=1\) the complex stationary equations give \(\psi'\equiv0\) and the complex derivative of the uniform-trial action in \(z\) vanishes. The corresponding complex action itself is \(H_*(v)\), using \(H\) above for its real part.

For large \(z\) one can switch the inner contour back to the straight ray. On unit spatial interval now put \(b=zT_*,\,J_c=[c-v e^{-(c-v)b r}]/(c-v)\) for constant \(c=3/4\), and
\[
 g=|J_c|+\tfrac14|b|\int_0^r
   e^{-(r-s)\min_{a\in[1/2,1]}\Re[(a-v)b]} |1-J_c(s)|\,ds .
\]
The deterministic variation-of-constants estimate gives \(|\widehat J|\le g\). Since \(\int A_k(1-A_k)=\sum_{i<j}|r_i-r_j|/k^2\), Jensen over a uniformly random perfect matching of the \(k\) labels (leave one uniformly chosen monomer if \(k\) is odd) yields the upper exponential rate
\[
 -\Re b+\log |b|+\tfrac12\log\iint
 g(r)g(s)e^{-(\Re b)|r-s|/2}\,dr\,ds .
\]
For even \(k\) the finite exponent in the pair kernel is \(-(\Re b)(1-1/k)|r-s|/2\); for odd \(k\) it is exactly the displayed exponent. This bound involves neither a saddle nor a fluctuating empirical distribution.

**Remaining proof obligations.** (i) Uniformly bound \(\Re T_*>0\) and \(\min_{a\in[1/2,1]}\Re((a-v)T_*)>0\), which permit the original cutoff ray rotation and exponential decay on its distant circular arc. (ii) Near \(z=1\) prove quantitative bounds \(C<C_*<2,\ \Re H_*(v)-H(z)\ge a(z-1)^2,\ M(z)\le m|z-1|\) with \(a>m^2/[4(2-C_*)]\). Use the uniform trial, the two exact stationary cancellations and bounds on its derivatives in \(z\). (iii) Outside this neighborhood up to the tail threshold, certify strict action descent with the finite empirical comparison, using a positive trial such as the uniform law or one reweighting by its trial field. (iv) Certify the displayed pair bound, or stronger age bound, strictly below the saddle for the larger scales up to an elementary infinite-tail bound. Treat \(z\to0\) by the overall \(z^k\) factor. All intervals must overlap on the full closed spectral half disk. (v) Write the joint central expansion for \(z=1+w/\sqrt{k}\) and Donsker bridge, including the scalar measure \(dz\). The second derivatives of the age ODE and empirical quadratic terms give a continuous complex quadratic form in \((w,W)\). The bound in (ii) supplies absolute integrability. Finite Gaussian approximation and the trace-norm determinant argument of the fixed-cutoff proof extend after adding one scalar normal; the nonzero Gaussian prefactor and compact uniformity must be verified for this joint integral.

For orientation (not certificates), at \(v=2i\) the uniform trial yields \(C\approx0.63\) at \(z=1\), and an action margin after the empirical error of about \(0.40(z-1)^2\) nearby. A one-step reweighted trial at \(z=1.8\) gives \(C\approx1.84\) and margin \(0.28(z-1)^2\). Along this scaled contour no moving-regulator ODE is required.
