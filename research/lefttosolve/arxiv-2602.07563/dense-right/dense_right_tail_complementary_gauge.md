# A complementary age formula and sharp ray cone for the balanced physical cutoff

With the notation of `dense_left_gap_tail.md`, let the outer cutoff be \(T=ct\), where \(t>0\), and initially take the ordered labels at \(c h_i\) for real \(0<h_1<\cdots<h_k<t\). Write \(X=(1+s/k)/2\) on each stage with \(s\) labels still to come, and 
\[
 W(h)=\exp\int_0^h (X-v)c\,ds,\qquad L(h)=1+\int_0^h cX(s)W(s)\,ds.
\]
The age equation gives \(J(ch)=L(h)/W(h)\). The ordered integrand, with its scalar factor and excluding its label Jacobian, equals exactly
\[
 \exp[-kct+(v-1)c\sum_i h_i]\prod_i L(h_i).                       \tag{1}
\]
Indeed the exponent from the \(k\) inverse \(W\) factors is \(\sum_s s(v-X_s)c\Delta_s\), while the original exterior exponent is \(-\sum_s s(1-X_s)c\Delta_s\). Their sum is \((v-1)c\sum_s s\Delta_s=(v-1)c\sum_i h_i\). This is a finite identity. It also holds on any absolutely continuous label curve \(\tau(r)\) from zero to \(T\), replacing \(ch_i\) by \(\tau(r_i)\) and \(c\,ds\) by \(d\tau\) in the definitions, with the stages taken in label order.

## An all-scale comparison

Write \(a=\Re c>0\), \(q=|c|\), \(\lambda=\Re((v-1)c)\). Since \(X\le1\), 
\[
 |W(h)|\le e^{-\lambda h},\qquad |L(h)|\le 1+q\int_0^h e^{-\lambda j}dj .
\]
Consequently the exact ordered-cube integral, including its \(k!\) symmetrization, the label Jacobians and \(e^{-kT}\), is bounded in absolute value by \(B(c,v,t)^k\), even when one first takes absolute values of the integrand inside the ordered integral, where
\[
 B=e^{-at}q\{I(\lambda,t)+q K(\lambda,t)\},\qquad
 I(\lambda,t)=\int_0^t e^{\lambda h}dh,\qquad
 K(\lambda,t)=\int_0^t(t-j)e^{\lambda j}dj.
\]
Here \(I=(e^{\lambda t}-1)/\lambda\), \(K=(I-t)/\lambda\) with \(I(0,t)=t\), \(K(0,t)=t^2/2\). This follows by symmetrizing the product upper bound from (1). The integral defining the second term is \(\int_{0<j<h<t}e^{\lambda(h-j)}dj\,dh\). In particular this compares the physical scalar integrand at any finite cutoff to an elementary expression, with no assumption on the sign of \(\lambda\).

The bound \(B\le q(t+qt^2/2)e^{-t\min(\Re c,\Re((2-v)c))}\) proves uniform, integrable far-tail separation wherever
\[
              \Re c>0,\qquad \Re((2-v)c)>0.                         \tag{2}
\]
For compact spectral and direction parameters in (2), \(q\) stays bounded, the exponential rate has a uniform positive lower bound, and a finite uniform cutoff can be chosen for comparison to any given continuous saddle action. The strict cone is a convex intersection of two open half-planes. The real-positive orientation belongs to it whenever \(\Re v<2\). Therefore the physical outer cutoff can rotate from the positive ray to any direction in (2), by integrals on distant circular arcs vanishing with the foregoing bound. Positive multiples of the unit directions on the interpolating arc are convex combinations of the two endpoint directions, since both endpoints have positive real part and the angular difference is below \(\pi/2\). At the origin one has \(B=O(t)\). Any real compact part of the natural disk other than its first pole has \(\Re v<2\); the same statement holds for complex compact subsets of \(\{|v|\le2\}\setminus\{2\}\). When changing the inner contour on a scalar tail back to a straight segment, finite ordered entire primitives establish equality at each fixed cutoff, irrespective of the deformation used in the central window.

The two cone inequalities are genuinely required for uniform absolute damping of the original cutoff in real examples. For real \(c=1\), \(v\ge2\), the region in which all \(h_i\) lie inside \([t-1,t]\) gives, by \(L\ge1\) in (1), a lower bound \(\exp(k[(v-2)t-(v-1)])\) on the whole positive cube integral when \(t\ge1\). At \(v=0\), with arbitrary complex \(c\), the ages \(J\) are identically one, and taking absolute values under the integral gives no radial decay for \(\Re c\le0\). The comparison alone does not establish dominance of a physical saddle on any particular finite range of cutoffs or exclude physical zeros.
