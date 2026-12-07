# A bounded-height physical Mellin saddle on the balanced natural circle

Put \(\sigma=(1-u)/(u-1/2)\). On all sufficiently large \(2k\)-by-\(2k\) boards, the physical transform is nonzero whenever
\[
   |\sigma-(-0.000075+0.00999972i)|\le2^{-27},
\]
and on its conjugate patch. The patch includes the point of the natural circle with \(|\sigma|=.01,\ \Im\sigma>0\), whose normalized \(u\) is within \(0.005001\) of the first pole. Indeed on the circle \(\Re\sigma=-3|\sigma|^2/4\). The displayed disk lies within \(\Re u<1\). This assertion alone does not join the fixed first-pole cap to a longer computed arc.

Use the actual conditional factor \(G_k\) and limiting holomorphic pressure \(f=\lim k^{-1}\log G_k\) of dense_right_tail_mellin_bounded.md and dense_right_tail_mellin_pressure.md. On compact subregions of their wedge, all scalar derivatives of \(f_k=k^{-1}\log G_k\) converge locally uniformly. For the given \(k,\sigma\) the exact Mellin integral is, up to the nonvanishing beta and physical factors,
\[
 \int_C \exp[-k\sigma y]G_k(y,\sigma)\,dy .
\]
The path may start on the positive real axis and continue on a ray with direction \(g=1-i\). At positive \(t=k\sigma\) with small \(|\sigma|\) the complex contour computes the original real integral by deformation; the circular arcs vanish at infinity since \(\Re(\sigma y)>0\), and the fixed-\(k\) sector estimate of the earlier balanced cap gives \(G_k\to1\) there. Continuing in \(\sigma\) along nonzero arguments from zero-angle to the spectral patch retains positive damping on this fixed final ray, with local uniform integrable bounds from the explicit wedge theorem as well. The beta factor and other rational normalizations are finite and nonzero here; the only beta poles have real \(t\) a nonpositive integer.

## Field enclosures and a stable derivative

Use \(c=\lambda\alpha y\), \(\lambda\) the coupling parameter (physical value 1), \(a,b,Z\) the normalized fields from the pressure proof. The checker encloses the two prefix/tail map outputs on a closed spatial mesh. It first selects arbitrary trial centers \(a_i,b_i\) and positive real weights \(w^a_i,w^b_i\), then bounds both the residual and the derivative norm on a ball in that weighted maximum norm. Write \(u_i,v_i,d_i\) for the enclosing disks of the two continuous factors \(y^2e^{-(1-s)y-ca(s)}, e^{-my-cb(m)}\) and the diagonal term \(qye^{-y-c(a+b)}\). The map takes the twice-integrated tail of the unnormalized \(m\)-marginal and the twice-integrated prefix of its \(s\)-marginal, each divided by \(Z\). For a direction bounded by its two spatial weights, the unnormalized marginal derivative divided by \(|c|\) is bounded by integrating the absolute product density times \(w^a(s)+w^b(m)\), including its diagonal term. For the normalized map derivative add the absolute map component times the integral of the \(s\)-marginal derivative majorant, then divide by \(|Z|\). Ordinary unnormalized \(Z\) is enclosed by integrating the difference from the exact uncoupled mass \(1-(1+dy)e^{-y}\), using \(e^{-c(a+b)}-1=(e^{-ca}-1)e^{-cb}+(e^{-cb}-1)\). This avoids a large roundoff-independent enclosure error. Each cumulative disk integration uses full-bin contributions plus a partial current bin with length in \([0,h]\); twice scanning handles both positive-part kernels. The positive derivative majorants can charge a whole partial cell.

For a stable derivative, write \(\pi_s,\pi_m\) for the normalized marginal densities on \([0,1]\), \(P_s(x)=\int_0^x\pi_s,\ \bar P_m(x)=\int_x^1\pi_m\). Integration of the derivative of the unscaled \(S\)-marginal gives
\[
 f'=\frac{q e^{-y-c a(0)}}Z+\lambda\alpha\int_0^1\bar P_m\,\pi_s
 +\frac{y e^{-y}}Z\int_0^1e^{-c(a+b)}(1-q-\lambda\alpha qP_s)\,dx.
\]
Indeed differentiate the \(S\)-marginal \(e^{S-y-\lambda\alpha A(S)}[\int_0^S e^{-M-\lambda\alpha B(M)}dM+q e^{-S-\lambda\alpha B(S)}]/Z\). Here \(A'=-\bar P_m,\ B'=P_s\). Its integral is one. Subtract that integral from its endpoint difference and use the free-endpoint equation \(f'=\pi_s(1)/y-1\). The identity initially uses real parameters and then holds on the continued branch.

## The scalar critical point and both rays

Use the center \(y_c=6.2007-1.9282i\) and the coefficients \(b_1=-.00037-.00815i,\ b_2=.000325+.00319i\) (in the checker \(y_c,b_1,b_2\) denote the nearest binary64 values). At \(y_c\), 32 overlapping closed coupling boxes connect the actual normalized solution at \(\lambda=0\) to \(\lambda=1\). The contractions along a radial segment from \(y_c\) to \(y_c+3/8\), then around the circle \(|w|=3/8\), are checked with containment of every previous inner ball in the next uniqueness ball at their common endpoint, separately for every spectral value in the supplied disk. The same coupling verification at the resolution used for the long scalar ray anchors that ray. The circle quadrants use \((1-t^2+2it)/(1+t^2)\) and derivative bound 2, with dyadic covering. Over the complete disk \(|w|\le3/8\) the maximum principle therefore gives
\[
 |f'(y_c+w)-\sigma-b_1 w-b_2w^2|<.000229,\qquad
 |f'(y_c)-\sigma|<.000067 .
\]
The shape-dependent field enclosures are only needed on the circle itself: the actual pressure is holomorphic throughout its interior by the independent conditional theorem. Uniform derivative convergence transfers these bounds, with constants .000230 and .000068, to all sufficiently large finite \(k\). Put \(\Phi_k=\sigma y-f_k(y)\). On \(|w|=.015\) the non-linear remainder of \(f_k'-\sigma-b_1w\) is at most
\[
 .000068+|b_2|(.015)^2
       +.000230\,\frac{.015}{.375-.015}<|b_1|(.015)
\]
by the Cauchy derivative bound on the cubic-error function. Rouché gives a unique simple critical point \(y_k\) in this disk. On \(|w|\le.20\), the same bound gives \(|f_k''(y_c+w)-b_1|<.0027\). Thus on each of the two segments joining \(y_k\) to \(y_c\pm g/8\),
\[
 \Re[\Phi_k(y_k+h)-\Phi_k(y_k)]>.0018|h|^2\quad(h\ne0).
\]
Indeed the angle of \(h\) differs from that of \(\pm g\) by at most \(\arcsin(.015/(.125\sqrt2))<.086\). The real quadratic coefficient before division by 2 is bounded below by \(.00815-2\sin(.086)|b_1|-.0027>.0036\). A uniform third derivative bound follows on a fixed neighborhood inside the verified wedge by normal convergence and Cauchy.

On the remaining fixed straight contour \(y=y_c+gx\), the limiting directional derivative \(\Re[(f'-\sigma)g]\) is strictly positive for \(\Im y_c\le x\le-1/8\) and strictly negative for \(1/8\le x\le8.25-\Re y_c\), with minimum signed margin \(>.0017\). These are the directed full-interval checks, including their endpoints and all spatial bins. Uniform convergence preserves these signs for large \(k\), so those sections are exponentially below the peak by the endpoint separations. The modified center contour computes the same integral by holomorphy. On the two center segments the standard scalar Gaussian gives a nonzero leading term of order \(k^{-1/2}\exp[-k\Phi_k(y_k)]\), with uniform relative error \(O(k^{-1/2})\). The two halves can have different inclinations. Each lies in the same open Gaussian descent sector as its respective direction \(g\) or \(-g\); rotate each half-Gaussian inside its own sector. Their sum is the complete oriented Gaussian, whose modulus divided by \(k^{-1/2}\) has a uniform positive lower bound because \(\Phi_k''\) is bounded and separated from zero.

For the scalar ends, the above certified pressure at the center gives \(\Re f(y_c)>.00032\). Using \(|y_k-y_c|<.015\), the estimated first two derivatives and local uniform convergence shows \(-\Re\Phi_k(y_k)>-.020\) uniformly for large \(k\). Indeed \(\Re(\sigma y_c)<.0189\), and the change of the full action on that small disk costs less than .00001 by the preceding derivative bounds. On the real initial interval \(0\le y\le \Re y_c+\Im y_c<4.28\), the ordinary unnormalized factor under absolute values is at most \(1-[1+(1-|q|)y]e^{-y}\) per ordinary label, since the physical pair repulsion has modulus at most one. The distinguished factor costs at most one. Monotonicity of that bound and \(-\Re\sigma<.000076\) give a uniformly asymptotic upper log rate below \(-.04\). On the outgoing section \(8.25\le Y\le32\), the scalar line has \(|\Im y|\le4.05+1.005(Y-8.25)\) and the stronger explicit tree certificate bounds both site activities by .00429. Each pair-partition site ratio then has modulus at most \(1.00429\). The ordinary explicit factor has log modulus at most \((1+|d||y|)e^{-Y}<.0019\); the distinguished factor costs \(O(1/k)\) in the per-site log. Throughout, \(\Re(\sigma y)>.039\). The rate is below \(-.032\) for large \(k\). Beyond \(Y=32\) the elementary infinite-wedge root estimates give site activity below .024, and \(\Re(\sigma y)\) increases with slope \(>.0099\). This is an integrable, uniformly separated tail. All scalar scales are therefore covered.

## Replay

Compile each file using the physical checker's IEEE binary64 convention and the flags below; the inherited primitives are from dense_left_outer_cert.cpp. The guard \(4\cdot10^{-14}(1+|x|)\), elementary-complex-exponential and real-logarithm enclosures, and checked hardware exceptions are as in that source. Rational closed parameter subcells are outwardly expanded. A successful small residual and derivative bound certify the profile regardless of how its unverified trial and weights were obtained.
~~~
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_root_tight.cpp -o dense_right_tail_mellin_root_tight
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_ray_tight.cpp -o dense_right_tail_mellin_ray_tight
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_anchor.cpp -o dense_right_tail_mellin_anchor
./dense_right_tail_mellin_root_tight 2048 128
./dense_right_tail_mellin_anchor
./dense_right_tail_mellin_ray_tight 1024 128
./dense_right_tail_mellin_bounded 256 1024 8.25 32 4.05 .011 380 1.005
~~~
The root run reported quadratic error \(0.00022804119637\), central slope defect \(0.0000660898932405\), and minimum branch overlap \(0.00161123663183\). The real pressure at the center was enclosed in \([.00032523,.00088578]\). The ray margin was \(0.00172043\), with all branch overlaps positive. The independent lower-resolution anchor had minimum overlap \(0.00335094857705\). The large-ray activity comparison gave \(0.004286704\) and \(0.002283932\) rounded up for the two root types. Each run exited successfully. The reported point is a finite-patch result; it does not supply a numerical lower radius for a cap of all points near the pole.
