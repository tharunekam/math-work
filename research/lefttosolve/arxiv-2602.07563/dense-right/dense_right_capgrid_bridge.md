# A physical circular Mellin arc joining the first-pole cap

On the balanced physical board, write \(\sigma=(1-u)/(u-1/2)\). For all sufficiently large ranks, the physical matching transform is nonzero throughout a neighborhood of the compact arc
\[
 |u|=1,\qquad 0.00006575\le |\sigma|\le0.01004.
\]
Both signs of the imaginary part are included. The interval overlaps the all-angle \(|\sigma|\le0.0001\) result and contains the former isolated \(|\sigma|=.01\) patch. This finite-height proof uses the independent conditional wedge theorem, its scalar pressure, and the large-height estimate on \(Y\ge24\). The complete bounded arc is certified by the six computations below.

## A scaled marginal and its derivative

Use the exact Mellin representation from dense_right_tail_mellin_physical_patch.md, with \(q=1/(2+\sigma),\ \alpha=(1+\sigma)/2,\ \eta=\lambda\alpha\). The coupling increases from \(\lambda=0\) to physical \(\lambda=1\). Put \(Y=\Re y\). For \(Y>4,\ |\Im y|<2+9(Y-4)/8,\ |\sigma|<1/8\), the conditional pressure \(f_k=k^{-1}\log G_k\) converges locally uniformly with its derivatives to the physical holomorphic pressure \(f\). The ordinary normalized Gibbs marginal from dense_right_tail_mellin_pressure.md has the reflection symmetry \((s,m)\leftrightarrow(1-m,1-s)\). This holds for the unique zero-coupling branch and persists under analytic continuation. For the one-dimensional field \(b(s)=\int(s-s')_+\,dP(s',m')\) the reflected field is \(a(s)=b(1-s)\). Set
\[
 B(s)=y e^{(1-s)y}b(s),\quad e_s=e^{-sy},\quad
 \pi_s(s)=y e^{-(1-s)y}p(s),\quad
 K u(s)=y\int_0^s e^{-(s-r)y}u(r)dr .
\]
Here \(\pi_s\) denotes the ordinary normalized \(s\)-marginal density. Write a reflected function as \(u^*(s)=u(1-s)\). With \(\phi_1(z)=(e^z-1)/z\), define
\[
 L=e^{-\eta e_s B^*},\quad R=L^*,\quad
 U=-\eta B^*\phi_1(-\eta e_sB^*),\quad V=1-e_s+ye^{-y}\int_0^s U^*(r)dr .
\]
Thus \(L-1=e_s U\) and \(V=\int_0^s ye^{-ry}R(r)dr\). Normalizing gives
\[
 \Delta=-1-(1-q)y+y\int_0^1\{U(V+1-e_s)+q(LR-1)\}\,ds,
 \qquad Z=1+e^{-y}\Delta,\qquad p=L(V+q e_s R)/Z .
\]
Indeed subtract the uncoupled triangular normalization and use \(L(s)R(m)-1=(L(s)-1)R(m)+(R(m)-1)\); integration of the second term is the reflected uncoupled prefix. The diagonal ordinary mass supplies the term containing \(q\). Two prefix integrations give \(P=Kp\) and the exact equation \(B=KP\). These formulas bound the normalized pressure and its first derivative without subtracting nearly equal unit terms. In detail, for \(S=e^y f'\) and \(F=e^y f\),
\[
 S=q L(0)/Z + y\int_0^1[\eta P^*p+LR(1-q-\eta q e_{1-s}P)/Z]ds,
 \quad F=\Delta\frac{\log(1+e^{-y}\Delta)}{e^{-y}\Delta}
          +\eta y\int_0^1 B^*p\,ds .
\]
The first identity follows by substituting the reflected marginal and its primitive into the integrated endpoint slope formula of dense_right_tail_mellin_physical_patch.md. For the second, use \(f=\log Z+\eta y\int a\,\pi_s\). The logarithm has the branch issuing from real positive normalization. On the validated balls both the series for the logarithm and the continuation through coupling select that branch.

For verification, enclose \(B\) about a piecewise constant complex trial profile on dyadic spatial bins with radius \(r w_i\), where each \(w_i>0\). The interval evaluation of the map gives a weighted residual. Its derivative is bounded by differentiating the formulas for \(L,U,V,\Delta,p\) and applying the positive convolution majorant twice. Specifically \(|\dot U_i|\le |\eta L_i|w_{N-1-i}\); the positive prefix then bounds \(\dot V_i\), followed by the product and quotient rules for \(\dot \Delta,\dot p\). For an input disk with center \(c_i\) and radius \(r_i\), propagate the convolution on a bin at distance \(t\) from its left endpoint by
\[
 c_i+ e^{-y t}(P_{\rm left}-c_i) + D(0,|y|t r_i).
\]
This follows from \(Y>0\). The positive convolution bound propagates its preceding endpoint by at most \((1+Y\Delta s)^{-1}\), with new integral at most \(|y|\Delta s\sup|u_i|\). These bounds include partial bins. A residual \(d\) and Lipschitz constant \(l<1\) give actual error at most \(d/(1-l)\) when this is inside the trial ball. The disk arithmetic and the finite Taylor tails are explicit in the source. Trial values and weights require no accuracy assumption. The Banach space may be taken as bounded measurable functions with pointwise supremum, in which the piecewise-bin balls are closed and the map output gives a continuous fixed point. At mesh endpoints either adjacent enclosure applies by one-sided limits of the continuous solution.

Every pressure evaluation separately anchors the enclosed solution to physical coupling. Dyadic coupling boxes cover \([0,1]\), starting with the known, field-independent map at zero. At a common endpoint the shadow of the preceding actual solution is contained in the next uniqueness ball, component by component. A final fine physical ball is contained in the terminal uniqueness ball. The physical pressure is analytic locally at each of these couplings by the independent wedge theorem and pressure continuation argument. Consequently the reflected field computes this pressure throughout each spectral and scalar input disk.

We also enclose \(S'=dS/dy\) at fixed \(\sigma,\lambda\). Differentiating \(K\) gives \(K'=(K-K^2)/y\). For a proposed derivative \(\dot B\), differentiate \(L,U,V,\Delta,Z,p\) to obtain \(\dot p\); the new derivative field is
\[
 K^2\dot p+2(K^2p-K^3p)/y.
\]
For example, \(\dot L=-\eta e_s L(\dot B^*-sB^*)\), \(\dot U=-\eta L\dot B^*+s(U+\eta B^*L)\). Its linear part is the previously bounded field derivative, so an arbitrary finite-difference trial with verified residual \(e\) is within \(e/(1-l)\) of the exact derivative. Direct differentiation of the displayed slope expression now encloses \(S'\). The code includes derivatives of both prefactors and normalization.

## Scalar descent along the complete arc

Use the decreasing parameter \(\rho=(h-1.3)e^{-h}\) on \(99/16\le h\le12\), where the code uses the binary64 value of \(1.3\) as an arbitrary constant. Set \(n=-3\rho/4+i\sqrt{1-9\rho^2/16}\), \(\sigma=\rho n\). This is precisely the upper-half \(\sigma\) image of the unit circle. The endpoint frequencies straddle \(.01004\) and \(.00006575\), respectively. Throughout the calculation \(|\sigma|<.011\).

In each closed parameter subcell, select a single complex trial center \(y_c\), and write \(b=\sigma e^{y_c}=(h-1.3)n e^{y_c-h}\). Let \(d=|S(y_c)-b|\), \(M=\sup |S'|\) on \(|y-y_c|\le s=.18\), all with verified bounds. The checker tests
\[
 |b|r(1-r)-Mr-d>0,\qquad r=.035.
\]
The analytic function \(S(y_c+w)-be^w\) therefore has a unique simple zero in \(|w|<r\) by comparison with \(-b(e^w-1)\) on that circle. The strict bounds and normal convergence give the same conclusion for \(f_k'-\sigma\) at all sufficiently large ranks; write its zero as \(y_k\).

Set \(g=1-i,\ a=1/8,\ \Phi=\sigma y-f(y)\), and compare \(\Phi''/\sigma=e^{-w}(S-S')/b\) with \(B_0=1-1/b\) on \(|w|\le s\). The error is at most
\[
 D=\frac{\sup |S'-1|+d+Ms}{|b|(1-s)}
                  +\frac{s}{1-s}|B_0| .
\]
The two chords joining \(y_k\) to \(y_c\pm ga\) each deviate in angle by at most \(\arcsin(r/(|g|a))\) from the corresponding direction \(\pm g\). Their entire lengths lie in this disk since \(|g|a<s\). The verified normalized quadratic curvature margin is
\[
 \tfrac12\Re(g^2 n B_0)-D-2r|B_0|/(|g|a)>0.
\]
Uniform convergence preserves positive real curvature along both chords at finite rank. In particular the two half-Gaussians lie in opposite descent sectors of the same quadratic form. Rotating them inside their respective sectors yields a full nonzero Gaussian with coefficient bounded away from zero in each compact parameter interval.

For the initial real segment, let \(L=\Re y_c+\Im y_c\) be its endpoint. The exact distinguished factor in modulus costs at most one. The ordinary one-site total mass with the real repulsive factor deleted is at most \(1-[1+(1-|q|)y]e^{-y}\), increasing for \(y\ge0\). Thus the upper asymptotic rate of the initial segment, divided by \(\rho\), is at most
\[
  {3\rho L}/{4}-[1+(1-|q|)L]e^{h-L}/(h-1.3).
\]
The center action divided by \(\rho\) has lower bound \(\Re[e^{h-y_c} F(y_c)/(h-1.3)-n y_c]\). On moving from center to saddle the action may lose at most
\[
 r\left[\frac{d+Mr}{|b|(1-r)}+\frac r{1-r}\right]
\]
in those same units, by integrating \(f'/\sigma-1=e^{-w} S/b-1\). The difference between these lower and upper rates exceeds the recorded initial margin, and hence persists for finite rank.

On \(y=y_c+gx\) the signed derivative of the limiting real action divided by \(\rho\) is
\[
  \Re\{g[e^{h-y}S(y)/(h-1.3)-n]\}.
\]
Directed interval disks cover every \(x\) in the incoming interval \([\Im y_c,-a]\) and outgoing interval \([a,x_0]\), with \(x_0=\max(3,24-\Re y_c)\) outwardly enlarged. The signs are positive and negative, respectively. On the remainder the large-height estimate of dense_right_tail_mellin_large_height.md implies \(|S(y)|\le1.02|y|+7\) for \(Y\ge24\) and \(|\sigma|\le.011\). Indeed \(|d_M+\alpha|<1.02\), its explicit constant \(C\) has modulus below 6 by \(|e^{-z}-1|\le|z|e^{|z|}\), and the remainder is below .060. The function \(e^{-x}(1.02|y_c+gx|+7)\) decreases for \(x\ge x_0\) by the Lipschitz estimate for the modulus. The code tests the resulting lower bound for the negative normalized slope at \(x_0\). The straight rays lie strictly inside the conditional wedge since \(L>4\) and \(|\Im y|=Y-L\) after crossing the real axis. The full center disk also lies strictly inside that wedge.

To transfer the remote part to physical finite rank, first restrict to any fixed \(x\le X\). Normal convergence transfers the strict slope bounds uniformly on this compact set. Choose a sufficiently large fixed \(X\): \(\min\rho>0\) and \(\inf\Re(gn)>0\) on this compact arc. The bounded site deletion ratios and explicit ordinary and distinguished normalizations of the infinite wedge theorem give \(|G_k|\le 2^k\) for all \(Y\ge32\) there. Consequently the real rate beyond \(X\) lies uniformly below the saddle action and thereafter decays at least linearly in \(x\) with strictly negative slope in this upper bound. This gives an integrable uniform tail. These estimates and the two central chords justify the nonzero scalar saddle asymptotic for the physical Mellin integral \(\int e^{-k\sigma y}G_k(y)dy\), exactly as in the first finite-height patch. The evaluated contours are valid by deformation initially at positive \(\sigma\) and continuation to the patch while \(\Re(\sigma g)>0\). The beta and exterior physical factors are finite and nonzero at the indicated nonreal marks.

All inequalities are strict on compact cells. Local holomorphy of the conditional pressure and finite-rank exact continuation, together with continuity of the field and the scalar margins and the uniform tail, give a common open neighborhood of the arc for all sufficiently large ranks. Complex conjugation gives the other half.

## Directed computation

The source includes dense_right_capgrid_field.cpp, dense_right_capgrid_derivative.hpp, and the original guarded disk operations in dense_left_outer_cert.cpp. The six independent commands are

~~~
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_capgrid_saddle.cpp -o dense_right_capgrid_saddle
./dense_right_capgrid_saddle 512 6.1875 7 26
./dense_right_capgrid_saddle 512 7 8 32
./dense_right_capgrid_saddle 512 8 9 32
./dense_right_capgrid_saddle 512 9 10 32
./dense_right_capgrid_saddle 512 10 11 32
./dense_right_capgrid_saddle 512 11 12 32
~~~

Each exited zero. Across all 186 closed cells the minimum Rouché margin exceeded .005319, rotated curvature exceeded .12881, signed finite-ray derivative exceeded .00044159, normalized initial action gap exceeded 1.51244, and infinite-ray negative derivative margin exceeded .99232. The initial real-action and curved-ray margins are in units of \(\rho\), as specified above. The external conditional and large-height results remain dependencies of this finite-height computation.
