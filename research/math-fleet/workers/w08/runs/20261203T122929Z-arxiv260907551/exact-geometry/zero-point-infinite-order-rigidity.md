# Infinite-order rigidity of an exact midpoint field at a zero

**Theorem.** Suppose a smooth cubic-symmetric field \(K\) on a Euclidean open set satisfies the exact dual midpoint identity of the problem and \(K(x_0)=0\). Every spatial derivative of \(K\) at \(x_0\) vanishes. Consequently a real-analytic solution on a connected domain that has a zero is identically zero.

The first-derivative statement already follows from the affine rigidity theorem in [affine-fourth-order-rigidity.md](../affine/affine-fourth-order-rigidity.md). The higher-order assertion uses the quadratic variation of the *exact* geodesic boundary-value problem, reduced to one-dimensional integrals along radial chords, and positive definiteness.

## The leading homogeneous field

Take \(x_0=0\) by translation. If the Taylor series is nonzero, let \(m\ge1\) be its first nonzero degree, and \(P(x)=D^mK(0)[x,\ldots,x]/m!\). On every fixed bounded coordinate ball the rescaled tensor of the pulled-back connection is
\[
K_r(x)=rK(rx)=r^{m+1}P_r(x),\qquad P_r\longrightarrow P
\]
in every fixed finite differentiability norm on compact subsets as \(r\downarrow0\). Indeed \(P_r(x)=r^{-m}K(rx)\) extends smoothly to \(r=0\) by the integral remainder for Taylor's formula. All original velocity bounds apply for sufficiently small \(r\) on every fixed bounded scaled chord. The local plus and minus boundary geodesics in the scaled variables stay close to the straight chord and have uniformly bounded scaled velocities by smooth shooting at zero connection.

For any fixed scaled chord consider the dual midpoint defect of the coefficient \(\alpha P_r\) as a function of \((r,\alpha)\). It is smooth near zero by the ODE and implicit function theorem. It vanishes for \(\alpha=0\) and is even in \(\alpha\). Since it vanishes at \(\alpha=r^{m+1}\) for small \(r>0\), Taylor's integral formula after division by \(r^{2m+2}\) shows that the coefficient of \(\alpha^2\) for \(P=P_0\) vanishes for every such chord. Also the usual vector quartic identity holds for \(P\). In fact this identity is homogeneous quadratic in a field and its first derivative, so it holds for each \(P_r\) by rescaling the identity for \(K_r\), and passes to the limit. We write it as
\[
2P_x(h,b)+5(D_qP)_x(h,h)-4(D_hP)_x(h,q)=0,\quad
  q=P_x(h,h),\quad b=(D_hP)_x(h,h). \tag{1}
\]
For \(m=1\), \(P\) is affine and the cited affine theorem rules it out. Henceforth \(m\ge2\).

## Radial chord test

Fix a vector \(h\), and use a parameter \(s\in[1-\delta,1+\delta]\) along the straight chord \(s h\), with \(0<\delta<1\). Put
\[
q=P_h(h,h),\quad L=P_h(h,\cdot),\quad
T=(D_qP)_h(h,h),\quad R=Lq.
\]
Here the subscript on \(P\) denotes the base point. For the positive connection \(\alpha P\), expand the boundary solution at fixed endpoints as \(s h+\alpha U(s)+\alpha^2 V(s)+O(\alpha^3)\). Both coefficients have zero boundary values. Homogeneity and the geodesic equation give
\[
 U=Q(s)q,\qquad Q''=-s^m,\qquad
 V''=-s^{m-1}Q(s)T-2s^m Q'(s)R.
\]
In the dual sum \(U\) cancels and the second-order term equals \(2V(1)\). The preceding blow-up argument therefore gives \(V(1)=0\) for every \(\delta\).

Set \(s=1+\delta z\), \(Q(s)=\delta^2 f(z)\) for \(z\in[-1,1]\), and let \(w(z)=(1-|z|)/2\), the midpoint Dirichlet kernel for minus the second derivative. We have
\[
 f(z)=\sum_{j=0}^{m}\binom{m}{j}\delta^j f_j(z),
 \qquad f_j(z)=\frac{z^{j\bmod2}-z^{j+2}}{(j+1)(j+2)} .
\]
Both the boundary conditions and \(f''=-(1+\delta z)^m\) follow directly. The exact identity \(V(1)/\delta^4=0\) now reads
\[
 0=A(\delta)T+D(\delta)R,\qquad
 A=\int_{-1}^1w(1+\delta z)^{m-1}f(z)\,dz,\quad
 D=\frac{2}{\delta}\int_{-1}^1w(1+\delta z)^m f'(z)\,dz .
\]
Both coefficients are even polynomials in \(\delta\). Using the even moments
\(\int w z^{2j}\,dz=1/((2j+1)(2j+2))\), with odd moments zero, gives

| coefficient | \(A\) | \(D\) |
|---|---:|---:|
| \(\delta^0\) | \(5/24\) | \(-m/12\) |
| \(\delta^2\) | \((m-1)(29m-18)/720\) | \(-m(m-1)(7m-4)/360\) |

The first row gives \(T=2mR/5\). Substitution into the second gives
\[
 -\frac{m(m-1)(3m-1)}{900}\,R=0 .
\]
Therefore \(R=0\). Positive definiteness and cubic symmetry give \(0=\langle h,Lq\rangle=|q|^2\). We have proved the first radial identity
\[
 P_h(h,h)=0\quad\text{for every }h. \tag{2}
\]

## Removing the remaining tensor slots

For any \(h,a\), differentiate (2) along \(a\) to get
\[
 (D_aP)_h(h,h)=-2La .
\]
Apply (1) at the translated base point \(x=h+\epsilon a\), with direction fixed at \(h\). There \(q=-2\epsilon La+O(\epsilon^2)\) and \(b=-2(m-1)\epsilon La+O(\epsilon^2)\). The second formula uses Euler's identity \(D_h(D_aP)_h=(m-1)(D_aP)_h\); its zero-order term is zero by (2). Also \((D_hP)_h(h,\cdot)=mL\). The three terms in (1), divided by \(\epsilon\) to leading order, are respectively
\[
 -4(m-1)L^2a,\qquad 20L^2a,\qquad 8mL^2a .
\]
Thus \((4m+24)L^2a=0\). Since \(L\) is self-adjoint, \(L=0\). This yields
\[
 P_x(x,v)=0\quad\text{for all }x,v. \tag{3}
\]

For fixed \(h,a\), set \(x(s)=s h+\epsilon a\), with \(s\) near one. Put \(Q_0=P_h(a,a)\) and \(A=P_h(a,\cdot)\). Identity (3) gives the exact radial replacements
\[
 P_{x(s)}(h,h)=\frac{\epsilon^2}{s^2}P_{x(s)}(a,a),
 \qquad P_{x(s)}(h,\cdot)=-\frac{\epsilon}{s}P_{x(s)}(a,\cdot).
\]
Their leading terms are \(\epsilon^2s^{m-2}Q_0\) and \(-\epsilon s^{m-1}A\), respectively. Differentiating in \(s\) gives leading terms for \((D_hP)_{x(s)}(h,h)\) and \((D_hP)_{x(s)}(h,\cdot)\). For the spatial derivative in an arbitrary direction \(w\), differentiate (3) to obtain \((D_wP)_x(x,v)=-P_x(w,v)\). At \(x=x(s)\) this implies
\[
 (D_wP)_x(h,h)
 =s^{-2}\big(2\epsilon P_x(w,a)+\epsilon^2(D_wP)_x(a,a)\big)
 =2\epsilon s^{m-2}Aw+O(\epsilon^2)|w|.
\]
The term \((D_wP)_x(x,x)\) vanishes by (3). Evaluate (1) at \(s=1\) and divide by \(\epsilon^3\). In the limit the three terms are
\[
 -2(m-2)A Q_0,\qquad 10 A Q_0,\qquad 4(m-1)A Q_0 .
\]
Their sum is \((2m+10)A Q_0=0\). Pairing with \(a\) gives \(|Q_0|^2=0\). Thus \(P_h(a,a)=0\) for every \(h,a\), and polarization gives \(P=0\), contradicting its definition.

This proves the infinite-order assertion. The analytic corollary follows by the identity theorem on the connected domain. A general nonconstant smooth solution could in principle be flat at a zero, and a nonconstant field may take no zero value. Neither case is disposed of by this theorem.
