# Smooth homogeneous fields on a sector without its vertex

**Theorem.** Let a cubic-symmetric Euclidean connection tensor satisfy the exact midpoint condition on an open sector, with smooth dependence on position there. Suppose \(K(sx)=s^mK(x)\) locally in the radial variable about a fixed vertex. Translate that vertex to zero. If \(m\notin\{-1,0,1\}\), then \(K=0\) on the sector. The vertex need not belong to the domain. No analyticity or polynomial dependence on position is required.

Under coordinate dilation by \(s>0\) the tensor pulls back to \(s^{m+1}K(x)\). For \(m\ne-1\), the rescaled tensors \(\lambda K\) are therefore midpoint invariant locally for all \(\lambda\) in an open interval about one. For each spatial chord center and direction the coefficient of each finite degree in the chord length in the midpoint sum is a polynomial in \(\lambda\). This follows by finite ODE Taylor expansion: at each order, the zero-boundary second derivative is forced by sums of derivatives of \(\lambda K\) applied to lower-order coefficients, and the zeroth-order chord is constant. Vanishing on an interval of \(\lambda\) makes each polynomial coefficient zero. In particular the coefficient of \(\lambda^2\) vanishes at every finite chord order. We use only orders four, six, and eight, also after differentiation in the position of the chord center. This argument does not require analyticity of the exact midpoint as a function of \(\lambda\).

Use the radial midpoint integrals and notation \(T,R,q,L\) from [the zero-point proof](zero-point-infinite-order-rigidity.md), now at real spatial degree \(m\). For \(s\) near one, a finite expansion of \(s^m\) has the same generalized binomial coefficients as there. The first two radial coefficient rows imply that \(R=0\) provided \(m(m-1)(3m-1)\ne0\). When \(m=1/3\), take the \(\delta^4\) coefficient of \(D+(2m/5)A\) in the same two radial moment functions. It is
\[
 -\frac{m(m-1)(m-2)(11m^2-21m+6)}{25200},
\]
nonzero at \(m=1/3\). Thus \(R=0\) in all cases of the theorem, and \(\langle h,R\rangle=|q|^2\) gives \(K_h(h,h)=0\) for all \(h\) in the sector.

Here are direct shifted-ray moment tests that also work at \(m=-6,-5\). For a ray shifted to \(x(s)=s h+\epsilon a\), define
\[
 q(s)=K_{x(s)}(h,h),\quad L(s)=K_{x(s)}(h,\cdot),\quad
 B(s)w=(D_wK)_{x(s)}(h,h).
\]
As in the zero-point proof, the quadratic variation on this straight segment is given by
\[
 U''=-q(s),\qquad -V''=B(s)U+2L(s)U',
\]
with all boundary values zero on \(s=1\pm\delta\). The chord-order Taylor coefficients of \(V(1)\) vanish.

Let \(F_n(s)\) solve \(-F_n''=s^n\) with zero endpoints. Under \(s=1+\delta z\), write \(F_n=\delta^2 f_{n,\delta}(z)\), and keep the weight \(w(z)=(1-|z|)/2\). Introduce the finite Taylor coefficients of
\[
 J_n(\delta)=-2\int_{-1}^1 w(1+\delta z)^n f_{n,\delta}(z)\,dz
   +\frac2\delta\int_{-1}^1 w(1+\delta z)^{n+1} f_{n,\delta}'(z)\,dz .
\]
Its constant coefficient is \(-(n+7)/12\). The coefficient of \(\delta^2\) is \(-n(7n^2+36n-35)/360\), equal to \(49/45\) at \(n=-7\). At least one of these two coefficients is nonzero for every real \(n\).

First let \(L=K_h(h,\cdot)\). Differentiating the radial double zero gives \(B(1)w=-2Lw\) at \(\epsilon=0\). Hence on the shifted ray
\[
 q(s)=-2\epsilon s^{m-1}La+O(\epsilon^2),\quad
 L(s)=s^mL+O(\epsilon),\quad B(s)=-2s^{m-1}L+O(\epsilon).
\]
The coefficient of \(\epsilon\) in \(U\) is \(-2F_{m-1}La\). Consequently the coefficient of \(\epsilon\) in \(V(1)/\delta^4\) is \(-2J_{m-1}(\delta)L^2a\). One of its two tested chord coefficients forces \(L^2a=0\), hence \(L=0\) by self-adjointness.

Now set \(A=K_h(a,\cdot)\), \(Q=K_h(a,a)\). From \(K_x(x,v)=0\) on the sector we obtain, by the two exact replacements in the zero-point proof,
\[
 q(s)=\epsilon^2 s^{m-2}Q+O(\epsilon^3),\quad
 L(s)=-\epsilon s^{m-1}A+O(\epsilon^2),\quad
 B(s)=2\epsilon s^{m-2}A+O(\epsilon^2).
\]
The coefficient of \(\epsilon^2\) in \(U\) is \(F_{m-2}Q\). Therefore the coefficient of \(\epsilon^3\) in \(V(1)/\delta^4\) is \(-J_{m-2}(\delta)A Q\). Again the two tested chord coefficients force \(AQ=0\), and \(\langle a,AQ\rangle=|Q|^2\) gives \(K_h(a,a)=0\) for every \(a\). Polarization completes the proof.

The degrees \(-1,0,1\) require other arguments. At degree \(-1\) dilation does not vary the connection coefficient. At degrees \(0,1\), the radial two-parameter quadratic-variation determinant used above is identically zero. The constant fields are permitted at degree zero.
