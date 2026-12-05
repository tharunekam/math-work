# An explicit balanced first-pole cap of width \(1/20002\)

For all sufficiently large \(k\), the \(2k\)-by-\(2k\) physical transform has no zeros on the closed natural disk wherever
\[
 0<|1-u|\le1/20002 .
\]
The proof works on the larger half-plane cap \(\Re(1-u)\ge0,\ 0<|\sigma|\le10^{-4}\), where \(\sigma=(1-u)/(u-1/2)\) and the function on the boundary is understood by meromorphic continuation. The numerator at the exceptional real pole is nonzero by the existing first-pole theorem. This extends the high-height cap of dense_right_tail_mellin_large_height.md using a directed one-dimensional boundary calculation. No finite-rank threshold is extracted.

## A uniform error in the scaled pressure derivative

Retain \(q,d,\alpha,B,C,I_0\) from the large-height proof and \(S=e^y f'\). The following enclosures hold simultaneously:
\[
 |S-By-C|<.161,\qquad |e^y f+B(y+1)+C|<.161
\]
whenever \(|\sigma|\le.00101,\ Y=\Re y\ge8,\ |\Im y|\le3+\tfrac98(Y-8)\). For \(Y\ge24\) the first follows from the analytic large-height estimate; the second is horizontal integration, valid in this smaller wedge too. It suffices to check the first estimate on the vertical initial and two sloping sides between heights 8 and 24. The top edge is already covered. For every fixed \(\sigma\) the true \(S\) is holomorphic over the entire bounded trapezoid by the prior conditional pressure theorem, independently of the success of any local field solver. The maximum modulus principle therefore extends the boundary estimate throughout the trapezoid.

Here is the concrete one-field solver used on its boundary. In the canonical equations of dense_right_tail_mellin_pressure.md reflection gives \(a(s)=b(1-s)\). For coupling \(\eta=\lambda\alpha\) set \(B_0(s)=y e^{(1-s)y} b(s)\), \(p(s)=e^{(1-s)y}\pi_s(s)/y\), where \(\pi_s\) is the ordinary probability marginal in scaled coordinates. Put \(e_s=e^{-sy}\),
\[
 L(s)=\exp[-\eta e_s B_0(1-s)],\quad R(s)=L(1-s),\quad
 L_s(s)=-\eta B_0(1-s)\phi_1(-\eta e_s B_0(1-s)),\quad R_s(s)=L_s(1-s)
\]
with \(\phi_1(z)=(e^z-1)/z\) extended at zero. Define
\[
 V(s)=1-e_s+y e^{-y}\int_0^s R_s(t)dt,\qquad
 \Delta=-1-dy+y\int_0^1[L_s(s)(V(s)+1-e_s)+q(L(s)R(s)-1)]\,ds .
\]
Then \(Z=1+e^{-y}\Delta,\ p(s)=L(s)[V(s)+q e_s R(s)]/Z\). These follow by factoring \((L-1)=e_s L_s\) and \((R-1)=e_{1-s}R_s\) in the ordinary marginal and freely swapping the triangular integral in \(Z\). With \(Kh(s)=y\int_0^s e^{-y(s-t)}h(t)dt\), set \(P=Kp\); the fixed point equation is \(B_0=KP\). Indeed the double integration gives \(y e^{(1-s)y}\int_0^s (s-t)\pi_s(t)dt\). The derivative formula of the physical-patch proof reads
\[
 S=\frac{qL(0)}Z+y\int_0^1\left[
 \eta P(1-s)p(s)+\frac{L(s)R(s)}Z(d-\eta q e_{1-s}P(s))
 \right]ds .
\]
Every term is bounded at large \(Y\) without subtracting two order-one numbers to recover an exponentially small derivative.

The spatial certificate dense_right_capgrid_field.cpp uses the weighted sup norm on bounded fields over the unit interval with piecewise constant positive weights and trial centers. Each product or analytic factor is enclosed by complex disks. For \(K\), the exact contribution of a constant on a bin or partial bin is integrated by the exponential formula. An error of modulus \(e\) on a bin of width \(h\) contributes at most \(h|y|e\), since \(\Re y>0\). For the nonnegative derivative majorants the incoming bound multiplies by at most \(1/(1+h\Re y)\) on a full bin. For intermediate points one can bound the outgoing magnitude both by the undiscounted incoming plus full-bin contribution, and by the maximum of the incoming and \(|y|e/\Re y\). Both propagate upper enclosures. In the field derivative the apparent derivative of \(L_s=(L-1)/e_s\) with respect to the reflected field is exactly \(-\eta L\). Thus ordinary product and quotient differentiation gives the coded derivative majorants for \(V,\Delta,p\), followed by two applications of the positive \(K\) scan. A fixed-point residual \(a\) and derivative bound \(D_0<1\) on a prospective ball of radius \(R\) guarantee a solution in its concentric ball of radius \(a/(1-D_0)<R\). Individual approximate trial values and weights need no accuracy hypothesis. The verified local branch equals the physical branch by continuation from zero coupling.

The boundary driver dense_right_tail_mellin_middle.cpp follows 32 closed coupling boxes from 0 to 1 at \(y=8\), 192 boxes on \(8+i[0,3]\), then 1,024 boxes following \(8+3i+(1+9i/8)[0,16]\). The entire closed spectral disk of radius .00101 is used in every box. At their common endpoint each previous inner spatial ball is contained componentwise in the new uniqueness ball. This identifies the physical branch across every box, including the change from the coupling anchor to the spatial path. Conjugating both \(y,\sigma\) covers the other sides. To extract the desired residual use
\[
 |S-By-C|\le |S-y+1.675|+.001+6|\sigma|+.76|\sigma||y| .
\]
The series for \(C(0)\) in the high-height proof gives \(|C(0)+1.675|<.001\). The maximum directed enclosure over all these boundary cells was 0.16020061381374, below .161. The large-height bound on the remaining edge was below .060. Reproduce with the existing finite/nearest and guarded binary64 convention:
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_middle.cpp -o dense_right_tail_mellin_middle
./dense_right_tail_mellin_middle 1024 64
~~~
The run exited with code zero. The two dependencies are dense_right_capgrid_field.cpp and dense_left_outer_cert.cpp.

## The saddle at every angle

Use \(0<r=|\sigma|\le10^{-4},\ L_0=\log(1/r)\ge\log(10000),\ \theta=\arg\sigma\in[0,\pi/2+2r]\) by conjugation and the physical half-plane condition. Denote the error above by \(\epsilon=S-By-C\); horizontal integration gives \(f(y)=-e^{-y}[B(y+1)+C+\widetilde\epsilon]\), \(|\widetilde\epsilon|<.161\).

As in the high-height proof the map \(y\mapsto L_0-i\theta+\log S(y)\) is a strict contraction on the closed disk of radius .5 around \(L_0+\log L_0-i\theta\). Indeed \(|S/L_0-1|<.32\): \(|\log L_0-1.675|/L_0<.07,\ \theta/L_0<.171\), the central radius and residual contribute at most \((.5+.161)/L_0\), and the two coefficient changes are bounded by \((.001+6r+.76r|y|)/L_0<.0005\). Thus the image lies within \(-\log(.68)<.386\) of the center. A unit Cauchy disk for \(\epsilon\) is inside the certified wedge on the saddle box, hence \(|S'|<1.162\). The Lipschitz norm is at most \(1.162/(.68L_0)\). Write the saddle as \(y_*=Y+iI\), \(A_*=S(y_*)\).

First \(Y\ge10.929,\ |I|\le2.072,\ rY<.0013\). The real part of \(A_*\) exceeds \(Y-1.84\), so \(Y=L_0+\log|A_*|>11.41\); its upper modulus satisfies \(|A_*|\le Y-1.24\). For the latter use real part at most \(Y-1.511\) and imaginary part at most 2.235, by the coefficient and error bounds, then square. In the sector near the positive real line use reality and Cauchy's theorem, giving
\[
 |\Im\epsilon(Y+iI,\sigma)|\le.161|I|+180|\Im\sigma| .
\]
The Cauchy disks have radii 1 in \(y\) and .00090 in \(\sigma\), respectively. Consequently
\[
 |I+\theta|=|\arg A_*|
 \le\frac{1.162|I|+(.76Y+186)r\sin\theta}{Y-1.84}
 < .142\theta\quad(\theta>0).
\]
Moreover \(I+\theta<0\) for \(\theta>0\). Indeed \(I\le-.858\theta\) and \(\Im A_*\le-.838|I|+(.76Y+186)r\sin\theta<0\). Thus for \(a=\tan(\theta/2)\) and \(h_0=-I/a\) we have
\[
 \theta/a\le h_0\le1.142\theta/a,\qquad 1.56<h_0\le2.284.
\]
At \(\theta=0\) use \(h_0=2\).

On the ray \(y=y_*+(1-ia)x,\ x\ge-h_0\) complete unit Cauchy disks remain in the wedge: the real intercept exceeds 9.12, the wedge half-width there exceeds 4, and its opening slope \(9/8\) exceeds \(a\le1.0003\). Thus \(|S'|<1.162\) everywhere on the ray. With \(g=1-ia,\ \Phi=\sigma y-f(y)\), the saddle Hessian satisfies \(\Re[g^2\Phi''(y_*)]>.87r|g|^2\). As in the high-height proof replace \(f'(y_*+gx)\) by \(\sigma e^{-gx}\); the projected derivative error divided by \(r\) is at most \(.244|x|e^{-x}\), since \(|g|^2 1.162/(Y-1.84)<.244\).

The outgoing derivative on \(0<h=x\le2\) is at least \(1-e^{-h}(1+.244h)>0\), and on \(h\ge2\) it is at least \(1-e^{-h}(1.416+.244h)>0\). For the incoming direction \(h=-x\in(0,\theta/a]\), it is at least \(e^h-1-.244he^h>0\), including \(h\le2\) for the real saddle. On the remaining \(\theta/a<h\le h_0\) one has \(-.142\theta\le\theta-ah\le0\); hence \(\cos(\theta-ah)+a\sin(\theta-ah)>.75\). On \(1.56\le h\le2.284\), \(e^{-h}+.244h<.661\) by convexity and the endpoint values. This gives the required positive derivative on the final piece as well.

On the initial real segment use \(H_{\rm up}\) from the high-height proof. Its upper bound increases to \(y_0=Y-h_0\), since at \(y_0\),
\[
 (|q|+(1-|q|)y_0)e^{-y_0}/r
 =(|q|+(1-|q|)(Y-h_0))e^{h_0}/|A_*|>1
\]
and at zero its undamped derivative exceeds \(r\); the minimum occurs at an endpoint. In the saddle value comparison, the correction \(|B+\widetilde\epsilon-\epsilon|/|A_*|<.139\), and the fraction
\[
 [1+(1-|q|)(Y-h_0)]/|A_*|\ge1/2
\]
uses \(|A_*|\le Y-1.24,\ h_0\le2.284,\ ||q|-.5|Y<.0004\). Consequently the advantage of the limiting saddle over this entire interval, divided by \(r\), is at least
\[
 \tfrac12 e^{h_0}-h_0-\cos\theta-.139 .
\]
For \(\theta\le1\) use \(h_0\ge1.83\); for \(\theta\ge1\) use \(h_0>1.56,\ \cos\theta\le\cos1\). Both bounds are positive.

Local normal convergence, the finite-saddle Gaussian evaluation, compact and infinite contour separation, and sequence compactness now apply exactly as in the high-height proof. The cap radius in \(u\) follows from \(2|1-u|/(1-2|1-u|)\le10^{-4}\).
