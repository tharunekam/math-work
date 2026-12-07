# Two physical disks at the edge of the balanced shooting arc

For every sufficiently large rank, the balanced physical transform is nonzero on the closed disks
\[
 |u-(1728\pm295i)/1753|\le2^{-21}.
\]
The natural-circle parameter of the upper center is \(t=27/32\). This result applies to both disks including those portions outside the natural circle. Integrability holds since the real part is strictly below one.

Work with \(v=2u\). Both the local curvature checker and the finite-shell verifier certify the original bounded-endpoint shooting equations, including the branch identified with the previous complete pressure arc by an initial-value inclusion at the center. The numerical center \(1.9714774672+0.3365658871i\) differs from the exact rational center by less than \(10^{-10}\), and \(2^{-20}+10^{-10}<0.0000019\). The verified quantities include the time density, the cone \(\min(\Re T,\Re((2-v)T))>0.54283\), and the consistent principal branch of the saddle action. The contour deformation and the integrable extreme tails use dense_right_shoot_physical_patch.md.

## A uniform quadratic inequality in the scalar and first-bin mass

Let \(z>0\) be the real dilation, and \(q\) the mass of labels in the first \(3/8\) of their interval. Use the histogram with that bin split and the real variation notation of dense_right_conditional_central.md. Put \(s=\max(|z-1|,|q-3/8|)\). The directional checker covers each face of the unit sup-norm square by 64 closed intervals and the range \(0\le s\le3/16\) by 24 equal radial intervals. For a direction, the histogram action has vanishing first derivative at the saddle and the first-variation field has zero spatial derivative there. With \(C(s)\) the conditional empirical coefficient, Taylor integration and Minkowski give
\[
 H(s)-H_*+\frac{M(s)^2}{4(c_0-C(s))}
 \le\int_0^s(s-t)H''(t)dt+
 \frac{(\int_0^s\|\partial_t\psi'_t\|_{L^2(W(s))}\,dt)^2}{4(c_0-C(s))},
 \qquad c_0=.995.
\]
The weight for each spatial cell is bounded over all terminal radii in the complete allowed direction interval. On radial cell \(j\), write \(s=(j+\theta)\Delta\), with \(0\le\theta\le1\). If \(P,H,M_0\) denote accumulated upper sums for the curvature, its double integral, and the mixed norm in units of radial mesh width, the curvature contribution divided by \(s^2\) is at most \((H+\theta P+\theta^2H_j''/2)/(j+\theta)^2\). Enclose \(\theta\) on 16 equal cells. The mixed norm average is bounded by the larger of \(M_0/j,(M_0+M_j)/(j+1)\), where \(M_j\) is the current upper bound. At \(j=0\) use the ordinary half-curvature and the full mixed norm. The post-completion-square surplus exceeds .00155422. The conditional age inequality therefore gives, on this entire square,
\[
 B_v(z,\mu)-D(\mu\|dr)
 \le H_*-.00155422s^2-.005D(\mu\|p_qdr).
\]
Here \(p_q\) has constant density inside each of the two bins with the prescribed mass. The second-order limit gives a strict joint Cameron–Martin gap in the scalar, first-bin mass and residual empirical bridge components, as proved in the conditional central note.

## All complementary real scalar and mass shells

The integer driver tiles \([1/16,16]\) by sixteen closed subintervals with rational endpoints. Each subinterval is checked in full in the guarded input spectral disk. Each spectral and radial enclosure covers its endpoints. The cutoffs below \(1/16\) and above 16 are controlled by the checked integrable extreme-shell bounds. For fixed scalar shells, use the one- and two-bin rate comparisons from the previously validated shooting patch. When the scalar is central, the two-bin mass recursion can finish any mass cell entirely in the quadratic square by the preceding inequality. The additional three-bin alternatives used on finite shells are as follows.

Split the label interval at \(1/4,5/8\), with masses \(m=(q,(1-q)a,(1-q)(1-a))\), \((q,a)\in[0,1]^2\). In bin \(j\), take the constant reference density \(m_j/|I_j|\), so the conditional age inequality of dense_right_conditional_age.md has weight \(m_j|I_j|F_j(1-F_j)\). Reference survival and its excess over the uniform survival are affine on each bin. The KL penalty is \(d(q\|1/4)+(1-q)d(a\|1/2)\) with binary relative entropy \(d\). Each binary minimum on a closed mass interval is attained by clamping its reference mass to that interval. The implementation lower-bounds this penalty using the lower endpoint of \(1-q\) and the nonnegativity of \(d\). The endpoint formulas use the continuous convention for zero mass. The forward reference-age and backward first-variation recurrences, combined diagonal term and empirical attenuation all use the previously proved formulas with these three masses.

Independently, the fixed-count elementary projection proof of dense_right_arc_projection.hpp applies within each consecutive bin. If \(P\) is the cumulative mass before a bin of mass \(m\), then \(X_{\rm hi}=1-P/2\), \(X_{\rm lo}=X_{\rm hi}-m/2\), and the reference midpoint is \(X_{\rm hi}-m/4\). The ranks outside the bin give exactly the one-body time coefficient \(P+(m-1)/2\), while the absolute pairwise distance term within this bin retains coefficient \(m/2\). This follows by expanding the ordered pair contribution for one variable in the bin, using the fixed order of variables in other bins. The usual pairing upper bound retains half the log of the integrated two-variable envelope weighted by the mass. For odd counts the bounded odd factor costs only subexponential order on the compact shell. The multinomial entropy is at most \(H(q)+(1-q)H(a)\), where \(H\) is binary entropy. The checker propagates the reference age across bin boundaries; only the local time-coordinate resets there. Its direction-projected error and nonlinear remainder are enclosed as in the two-bin comparator. Both alternatives upper-bound the same fixed-count term, so the mass-square recursion can select either on each subrectangle. Polynomially many integer count vectors preserve every strict exponential margin.

The shell verifier may also use a straight ordered contour for the entire scalar shell, independently of its empirical configuration. To keep a single curved saddle action in a scalar neighborhood of one, dense_right_threeblock_center.cpp rechecks \([15/16,17/16]\) with straight alternatives disabled whenever the scalar interval intersects \([.94,1.06]\). Hence near one, the noncentral counts are exponentially separated directly on the curved saddle contour. The local Gaussian mass admits the empirical moderate-deviation bound and nonzero complex Gaussian limit of dense_right_entropy_lift.md. Taken with the fixed-scale separation, uniform cone and explicit local Hessian gap, this proves uniform physical nonvanishing on the upper disk. Conjugation gives the other disk. These disks have their own local pressure branch and require no additional winding computation.

## Reproduction

Use the guarded binary64 convention of the balanced physical checker, with contraction of floating-point products disabled. The small fixed value printed as the first margin by each outer-shell program is a placeholder. The Gaussian surplus comes from the separate directional calculation.
~~~sh
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_directional_prefix.cpp -o dense_right_directional_prefix
SR=.1875 STAGES=24 ./dense_right_directional_prefix 4096 1.9714774672 .3365658871 .0000019 64 1
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_threeblock.cpp -o dense_right_threeblock
python dense_right_threeblock_cover.py > dense_right_threeblock_cover.out
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_threeblock_center.cpp -o dense_right_threeblock_center
SCALAR_LO=.9375 SCALAR_HI=1.0625 CENTRAL_RADIUS=.1875 ./dense_right_threeblock_center 8192 1.9714774672 .3365658871 .0000019 128 1 > dense_right_threeblock_center.log
~~~
