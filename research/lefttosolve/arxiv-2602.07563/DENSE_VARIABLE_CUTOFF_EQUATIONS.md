# Conditional saddle equations for a variable real cutoff penalty

This note derives a scalar-contour reduction for the balanced board \(m=n=2k\). It gives necessary equations and a way to compare them with the independent-gap tail bound. It does not establish the required global moving saddles.

Keep the pair Hamiltonian of DENSE_BALANCED_LIMIT_ODE.md, but replace the outer time penalty \(T\) in the per-label limiting objective with \(\lambda T\), where \(\lambda>0\). At any smooth positive stationary solution its normalized \(U\) marginal at its terminal time \(T\) is \(\lambda\), by the same dilation and integration-by-parts calculation as for \(\lambda=1\). Use the uniform quantile \(x\in[0,L],\,L=1/2,\ X=1-x,\ A=1-2x\). If the \(U\) marginal density at time \(t(x)\) is \(2P(x)\), then \(t'=1/P,\ P(L)=\lambda/2\).

The one-site \(M\)-conditional integrals are \(H(t)\) for the whole conditional mass and \(S(t)=e^{-vt}g_{\rm old}(t)/v\) for the overshoot atom. Put
\[
 Y=vH/2,\quad D=vS/2,\quad d=1-D/Y,\quad
 f(x)=\int_x^L \frac{ds}{Y(s)},\quad J=Y f.
\]
Here \(Y(0)=D(0)=1/2\) and \(d(0)=0\). Derivatives in time obey \(\dot Y=XD,\ \dot D=(X-v)D\), directly from the integrated one-site density. The conditional tail at \(r<x\) is \(1-(Y(r)-D(r))/Y(x)\). Its average over uniform \(x\) gives \(B(r)=1-2r-2d(r)J(r)\). Also \(\log P\) differentiates in time to \(v-1+B/2+X(1-d)\), because the \(U\)-marginal is proportional to \(f_{\rm old}(t)H(t)\). Therefore the fixed-interval boundary problem is
\[
\begin{aligned}
 P'&=v+1/2-2x-d(J+X),\\
 d'&=(1-d)(v-Xd)/P,\\
 J'&=X(1-d)J/P-1,\\
 d(0)&=0,\qquad P(L)=\lambda/2,\qquad J(L)=0 .
\end{aligned}
\]
At \(v=0\), \(d=0\) and \(P=\lambda/2+x(L-x)\). At \(\lambda=1\) the known pressure saddle agrees with this system, where \(P=YE\).

On any regular stationary family with terminal parameter \(\lambda\), the endpoint is \(T=\int_0^L dx/P\). The limiting stationary log integrand for the *physical* time penalty \(1\) is
\[
        H_1(\lambda,v)=-T-\log(2P(0))-\tfrac12\int_0^L A B\,dt .
\]
Indeed the one-site partition times \(v\) is \(1/(2P(0))\) by evaluating the marginal density at zero. The mean-field correction subtracts the duplicated pair expectation. Differentiation along a smooth real positive stationary family (with the usual free-boundary stationarity) gives \(\partial_\lambda H_1=(\lambda-1)\partial_\lambda T\); the identity continues wherever that family continues holomorphically. Thus \(\Re\partial_\lambda T<0\) on a real \(\lambda\)-interval would give strict descent away from \(\lambda=1\) for the physical contour \(T(\lambda,v)\). One must separately produce the stationary family, bound its conditional fluctuations there, and control the physical contour outside its range.

For orientation only, the numerical solver dense_left_regulator_scan.py gives \(T(1,2i)\) near \(0.678+0.364i\). At \(\lambda=0.6\) it gives \(T\) near \(0.959+0.616i\) and the empirical bound near 1.92. The cutoff tail bound (3) of the independent-gap note, with real reference replaced by zero, falls short by about 0.57 in per-label log relative to the principal saddle. At \(\lambda=0.2\) that tail bound nearly reaches the required level, but the empirical bound exceeds 22. These numbers are numerical diagnostics and do not certify overlap or nonoverlap of any exact physical asymptotics.
