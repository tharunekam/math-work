# Doubled diagonal geometry and its energy identity

Take the positive product connection with field \((K(p),-K(q))\) on two Euclidean copies. Write the geodesic joining two diagonal points as \((p(t),q(t))=(z+n,z-n)\), its tangential and normal coordinates relative to the diagonal. Thus \(z=(p+q)/2,\ n=(p-q)/2\). The arithmetic midpoint condition says that \(z(1/2)\) is the arithmetic mean of the two diagonal endpoints. At both endpoints \(n=0\). Factor swap interchanges the connection with its metric dual and preserves all diagonal data. It is a genuine global isometry of the doubled Euclidean space.

Put \(v=z'\), \(w=n'\), \(\bar K=[K(z+n)+K(z-n)]/2\) and \(\tilde K=[K(z+n)-K(z-n)]/2\). The exact product equations are
\[
\begin{split}
z''&=-\tilde K(v,v)-2\bar K(v,w)-\tilde K(w,w),\\
n''&=-\bar K(v,v)-2\tilde K(v,w)-\bar K(w,w).
\end{split}
\]
For any tensor \(A\), lower its output to get \(C_A\). Cubic symmetry cancels the tangential-tangential-normal term in the following scalar identity:
\[
\frac{d}{dt}\left(\frac12|v|^2-|w|^2\right)
 =-C_{\tilde K}(v,v,v)+3C_{\tilde K}(v,w,w)+2C_{\bar K}(w,w,w).
\]
This cancellation determines the relative weight \(-2\) between the tangential and normal kinetic energies. The remaining expression has no uniform sign, even for genuine constant solutions. For instance, for scalar constant \(K=1\) and distinct endpoints, \(p(t)=\log[(1-t)e^{p(0)}+te^{p(1)}]\) and \(q(t)=-\log[(1-t)e^{-p(0)}+te^{-p(1)}]\) give nonzero \(w=(p'-q')/2\) on both halves, with \(w(1-t)=-w(t)\). Here the displayed right side is \(2w^3\).

The normal midpoint velocity would suffice: for endpoints \(x,x+\epsilon h\), using the two signed cubic-order boundary expansions in [the subdivision note](subdivision-and-quarter-reflection.md) gives
\[
 n'(1/2)=\frac{\epsilon^3}{24}(D_hK)_x(h,h)+O(\epsilon^4).
\]
An improvement to \(o(\epsilon^3)\) would force \(DK=0\) by the polarization there. Even equality of the individual Euclidean midpoint speeds up to squared-speed difference \(o(\epsilon^4)\) would suffice by the Killing theorem, since
\[
 |p'(1/2)|^2-|q'(1/2)|^2
 =4\langle v(1/2),w(1/2)\rangle
 =\frac{\epsilon^4}{6}(D_h C)_x(h,h,h)+O(\epsilon^5).
\]
The swap isometry alone does not force this orthogonality: it exchanges the plus and minus product geodesics, while the midpoint constraint prescribes \(z(1/2)\), not \(n'(1/2)\). The displayed energy identity supplies no sign from which to deduce it.
