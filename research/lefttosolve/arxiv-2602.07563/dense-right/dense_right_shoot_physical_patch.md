# A physical patch at (24±7i)/25 on the balanced natural circle

For all sufficiently large ranks, the balanced physical transform is nonzero on both closed disks \(|u-(24\pm7i)/25|\le2^{-18}\). In the rational natural-circle parameter this is the patch at \(t=3/4\), with \(v=2u=(48+14i)/25\) on its upper center.

Use the physical proof of dense_right_joined_segment.md through its ray deformation, weighted central window, scalar ends and local nonzero Gaussian factor. The time density and saddle action now come from the pressure shooting verifier of dense_right_pole_pressure_shoot.md. The local mesh solution is certified on the entire input disk in v and identified, at its numerical center, with the connected canonical shooting sweep by the initial-value ball inclusion there. The center rounding error is smaller than the difference between the guarded disk radius .0000077 and \(2^{-17}\). Thus the anchor and branch continue through the whole stated physical patch. The complex E(0) avoids the negative real cut and the saddle ray is admissible. 

On finite shells the simpler complementary-gauge estimate can also use the exact integrated bound \(e^{-az}|T_*|(I+|T_*|K)\), where \(a=\Re T_*,\ c=\Re[(v-1)T_*],\ I=(e^{cz}-1)/c,\ K=(I-z)/c\); the checker uses this formula only when \(c>.15\). Other finite-shell alternatives are the grouped one-bin and two-bin real-direction projection bounds and the new finite mass-conditioned Anderson–Darling bound of dense_right_conditional_age.md. These bounds are applied to each fixed value of the empirical mass in \([0,3/8]\); hence different alternatives may be chosen on different closed mass cells. All successful conditional cells have strict uniform slack below the conditional integrability threshold, since their number is finite.

For accurate centered evaluations let \(p= q/c\) on the first bin, \(p=(1-q)/(1-c)\) on the second, now with \(c=3/8\). Let \(A_0=1-r,X_0=(1+A_0)/2,J_0\) be the uniform reference at scalar 1. The true age ratio \(1+R=J_{q,z}/J_0\) has initial value one, and
\[
 R'=-[\beta X_0/J_0+\beta((z-1)(X_0-v)+z(A-A_0)/2)]R
 +\beta[(z-1)(X_0/J_0-X_0+v)+z(A-A_0)(1/J_0-1)/2].
\]
Calculate the reference age from the forced equation for \(J_0-X_0/(X_0-v)\). The saddle action subtraction is made exactly by
\[
 H_p-H_*=-\Re[(z-1)T_*]+\log z-D_{\rm bin}(q\|c)
 +\int(p-1)\log|\beta J_0|+\int p\log|1+R|
 -\tfrac12\int\Re\beta\{(z-1)A(1-A)+(A-A_0)(1-A-A_0)\}.
\]
The \(\beta'/\beta\) term for the conditional first variation is obtained directly from the certified pressure fields. At \(x=r/2\), \(X_0=1-x\), \(Y=1/2+y\), and
\[
 g=y/X_0-\int_0^x y(s)/(1-s)^2ds,\quad Y_x=X_0g_x,\quad
 g_x=(1-vg/Y)/E,\quad E_x=-1+v/Y.
\]
Hence \(\beta'/\beta=-(Y_x/Y+E_x/E)/2\). No numerical differentiation of trials is used. The adjoint propagates backwards with integrating factor \(\exp[-\int b(X-v)]\), with forcing \(p/J\). The mass rate includes the minimum binary KL on the closed mass interval (attained at the projection of c), the maximum legitimate nonnegative weight and attenuations across every closed spatial cell. Only its difference to the true saddle action is used.

For speed, group existing fine spatial interval enclosures: pointwise \(\beta\) and its logarithmic derivative on a group use a covering disk for all fine cells. Endpoint integrals of \(\beta\) use the mean of the fine disks. This gives the same continuous-cell enclosures for the one/two-bin estimate, including signed ordered-time differences, as in the previous proofs. Every positive quadrature and complex disk operation uses the same guarded binary64 convention.

Compile and run
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_shoot_physical.cpp -o dense_right_shoot_physical2
./dense_right_shoot_physical2 8192 1.92 .56 .0000077 512 1
~~~
The checker exited zero. Its post-debit Gaussian margin was 0.00516370626792, uniform tail margin 0.00000999999996, ray-cone margin 0.814327976517, and Gaussian window upper endpoint 1.1484375. The full output is in dense_right_shoot_physical2_t75.log. The greater connected region requires additional spectral and closing-contour checks.
