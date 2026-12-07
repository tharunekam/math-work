# An explicit all-angle asymptotic first-pole cap on the balanced board

For all sufficiently large ranks \(k\), the physical \(2k\)-by-\(2k\) transform has no zeros at
\[
 0<|1-u|\le 2^{-39},\qquad |u|\le1 .
\]
The argument also gives locally uniform nonvanishing at every fixed nonzero \(\sigma=(1-u)/(u-1/2)\) with \(0<|\sigma|\le e^{-26}\) and \(\Re(1-u)\ge0\), including the natural-circle boundary. The shrinking-to-zero end uses the existing fixed-aspect pole theorem. The new explicit lower bound on its radius comes from the high-height scalar estimates below. Finite heights between this region and the isolated natural-circle patch at \(|\sigma|=.01\) are outside the conclusion of this note.

Use the exact balanced conditional factor, root estimates and pressure convergence of dense_right_tail_mellin_bounded.md and dense_right_tail_mellin_pressure.md. Write \(Y=\Re y,\ D=Y+1,\ \eta=y/Y,\ c=|\eta|,\ q=1/(2+\sigma),\ d=1-q,\ \alpha=(1+\sigma)/2\). On the part of the previously proved wedge
\[
 Y\ge24,\qquad |\Im y|\le 2+\tfrac98(Y-4),\qquad |\sigma|\le.011
\]
we have \(1\le c<1.51,\ |\alpha|<.506,\ |q|<.504,\ |d|<.51\). With \(f=\lim k^{-1}\log G_k\) on the physical branch, define \(S=e^y\partial_y f\). We will prove
\[
 S=By+C+\epsilon,\qquad B=d+\alpha,\qquad
 C=2e^{-\alpha}-(1+B)+2BI_0,\qquad
 I_0=\int_0^\infty(e^{-\alpha e^{-z}}-1)\,dz,\qquad
 |\epsilon|\le10^5D^3 e^{-Y}<.060 .
\]
The same upper bound .060 applies to \(\widetilde\epsilon(y)=\int_0^\infty e^{-h}\epsilon(y+h)\,dh\), and
\[
 f(y)=-e^{-y}\,[B(y+1)+C+\widetilde\epsilon(y)] .
\]

## One reflected marginal and its first correction

In unscaled variables reflect \(X=y-S_{\rm label}\) and put \(V=M_{\rm label}\), both measured along \([0,y]\). Triangular order means \(X=\eta x,V=\eta s,\ x+s\le Y\). The ordinary base measure is \(d\mu=e^{-X-V}dX\,dV\) plus \(q e^{-y}dX\) on \(X+V=y\). The two ordinary marginals of the canonical field coincide by reflection and continuation from zero coupling. In these coordinates the physical canonical solution is
\[
 H(z)=\alpha\int(z+V-y)_+\,dP,\qquad
 dP=Z^{-1}e^{-H(X)-H(V)}d\mu,\qquad \int dP=1 .
\]
The positive part along the straight line means \(\eta\) times its real-coordinate positive part. The \(X\) marginal density with respect to \(dz\) is
\[
 p(z)=Z^{-1}e^{-z-H(z)}
 \left[\int_0^{y-z} e^{-m-H(m)}dm+q e^{-(y-z)-H(y-z)}\right] .
\]

Here are explicit bounds proving both branch selection and the accuracy needed below. The variation of either base marginal is bounded by \(c^2 e^{-s}ds\), since its exact density is \(c^2e^{-s}+(c|q|-c^2)e^{-Y}\). In particular \(\|\mu\|<2.29\). Write
\[
 K F(r)=|\alpha|c\int(r+s-Y)_+ F(x,s)d|\mu|,\qquad
 w=e^{x-Y}+e^{s-Y},\qquad P_Y=1+Y+Y^2/2.
\]
Then \(K1(r)\le1.75e^{r-Y}\), \(K w(r)\le1.75 P_Y e^{-Y}\). For the \(e^{s-Y}\) term the marginal bound contributes at most \(|\alpha|c^3(Y^2/2)e^{-Y}\). For \(e^{x-Y}\) the triangular bulk integral contributes at most \(|\alpha|c^3Y e^{-Y}\) since \(\int(r+s-Y)_+ e^{-s}ds\le1\). Its diagonal contributes at most \(|\alpha|c^2 |q| e^{-Y}\) by that same integral. Also \(\int w\,d|\mu|\le2c^2 Y e^{-Y}\) and \(w\le1+e^{-Y}\).

Consider the entire closed ball given by \(|H(\eta r)|\le1.9e^{r-Y}+.005\). The uncoupled value is \(Z_0=1-(1+dy)e^{-y}\). Since \(e^{1.9w}-1\le5.7w\),
\[
 |Z-Z_0|\le 2.29(e^{.01}-1)+5.7e^{.01}\int w\,d|\mu|,
 \qquad |Z|>.976 .
\]
The normalized field map sends the ball into
\[
 |H_{\rm new}(\eta r)|\le1.82e^{r-Y}+11P_Ye^{-Y},
\]
which is strictly inside the ball. This works along the complete real path multiplying \(\alpha\) in the interaction by \(\lambda\in[0,1]\), with \(q,d\) fixed.

For contraction on the ball use the norm with single-field weight \(w_{1/2}(r)=e^{(r-Y)/2}\), and write \(W=w_{1/2}(x)+w_{1/2}(s)\). Then \(KW(r)\le12 e^{-Y/2}w_{1/2}(r)\), \(\int W\,d|\mu|\le4c^2e^{-Y/2}\). For the first inequality the \(s\)-marginal gives an integral of \((r+s-Y)_+ e^{-s/2}\) bounded by \(4e^{(r-Y)/2}\). For the \(x\) term, its bulk marginalization uses \(\int_0^{Y-s}e^{-x/2}dx\le2\); the diagonal contribution uses the same \(e^{-s/2}\) integral with prefactor \(|\alpha|c^2|q|e^{-Y}\). After factoring out \(e^{-Y/2}w_{1/2}(r)\), the resulting sum is at most \(6|\alpha|c^3+4|\alpha|c^2|q|e^{-Y/2}<12\). The absolute map at each \(r\) is also bounded by \(1.75e^{1.911}e^{r-Y}/.976<12.3w_{1/2}(r)\). Thus its normalized derivative norm is at most
\[
 (e^{1.911}/.976)[12+12.3(4c^2)]e^{-Y/2}<880e^{-Y/2}<1 .
\]
Banach's theorem and the small-coupling pressure formula identify the resulting unique fixed point as the physical continuation.

The improved image bound gives, for that fixed point,
\[
 |Z-1|\le35D^2e^{-Y},\qquad
 |H(z)-\alpha e^{-(y-z)}|\le110 D^2e^{-Y}.
\]
For the first inequality charge \((1+.51cY)e^{-Y}\) for the base, \(2.29(e^{22P_Ye^{-Y}}-1)\) for the constant image error, and \(e^{22P_Ye^{-Y}}(e^{1.821}-1)\int w\,d|\mu|\) for the weighted image. For the second, the exact unnormalized flat-field image is
\[
 \alpha[e^{-(y-z)}-e^{-y}(1+z+dz^2/2)] .
\]
The change in the numerator is bounded by \((e^{22P_Ye^{-Y}}-1)K1+e^{22P_Ye^{-Y}}(e^{1.821}-1)Kw\). Divide by .976 and charge \((35D^2e^{-Y}/.976)K1\) for normalization. These bounds, with \(P_Y=(D^2+1)/2\), imply the displayed 110.

Define \(g_0(z)=e^{-\alpha e^{-z}}\), \(g(z)=g_0(z)(1-de^{-z})\). Then
\[
 |e^z p(z)-g(y-z)|\le E,\qquad E=2000D^2 e^{-Y}<.00005 .
\]
For detail, the change in the square bracket of the marginal formula from \(1-de^{-(y-z)}\) costs at most
\[
 6.2[c(1.82Y+11P_Y)+|q|(1.82+11P_Y)]e^{-Y}
\]
using \(|e^{-H}-1|\le6.2|H|\) and the improved image bound. Use \(|e^{-H(z)}|\le6.2\), \(|e^{-H(z)}-g_0(y-z)|\le6.2(110D^2)e^{-Y}\), \(|1-de^{-(y-z)}|\le1.51\), \(|g_0|\le1.66\). Dividing by .976 and accounting for \(|Z-1|\) proves the claim. Finally \(f\to0\) on horizontal rays by \(f=\log Z+\int H(X)dP\), the improved image bound and the marginal variation bounds. The branch of \(\log Z\) is the one close to zero, fixed at zero coupling.

## Evaluation of the scalar logarithmic derivative

Let \(T(z)=\int_z^y p(x)dx\), and let \(P_\times\) denote the mass of \(X+V'>y\) under independent canonical labels. The marginal derivative identity in dense_right_tail_mellin_physical_patch.md becomes
\[
 S=\frac{q e^{-H(y)}}{Z}+\alpha e^y P_\times+
 \frac{1}{Z}\int_0^y e^{-H(z)-H(y-z)}[d-\alpha q T(z)]dz .
\]
For the crossing term, changing variables to the sum \(y+w\) gives
\[
 e^y P_\times=\int_0^y e^{-w}\int_w^y [e^x p(x)] [e^{y+w-x}p(y+w-x)]\,dx\,dw
 =y-1+2I_g+\xi,\quad |\xi|\le24500D^3 e^{-Y}
\]
where \(I_g=\int_0^\infty(g-1)=I_0-d(1-e^{-\alpha})/\alpha\). Replacing each bracket by its \(g\) approximant costs at most \(c^2Y(5.02+E)E\), using \(|g|<2.51\). The remaining inner integral is the convolution of \(g\) with itself at \(h=y-w\). Since \(|g-1|\le1.7e^{-\Re z}\), it equals \(h+2I_g\) up to \(c(4+3\Re h)e^{-\Re h}\). Indeed both omitted tails of the linear terms and the product \((g-1)(g-1)\) have these bounds. Integration along the ray to infinity gives the same \(I_g\) as the real positive axis by the exponential series. The remaining outer integral and its endpoint error fit within the indicated 24500.

Similarly, with \(J_0=\int_0^y e^{-H(z)-H(y-z)}dz,\ J_1=\int_0^y e^{-H(z)-H(y-z)}T(z)dz\),
\[
 |J_0-(y+2I_0)|\le2200 D^3e^{-Y},\qquad
 |J_1-(1-e^{-\alpha})/\alpha|\le25000D^3e^{-Y}.
\]
Replacing the two-field exponential by \(g_0(z)g_0(y-z)\) costs at most \(2(110)(6.2)D^2e^{-Y}\) pointwise, using \(|H(z)|+|H(y-z)|\le1.821\) and \(|\alpha|(e^{-\Re z}+e^{\Re z-Y})\le.507\). Here \(|g_0-1|\le .85 e^{-\Re z}\) and the same convolution estimate applies to \(J_0\). For \(J_1\) first replace \(T(z)\) by \(e^{-z}\), costing pointwise
\[
 |T(z)-e^{-z}|\le(1+1.7cY)e^{-Y}+cE e^{-\Re z}.
\]
This follows by integration of the marginal approximation. Multiply by the two-field modulus \(\le6.2\) and integrate. Compare the remaining integral with \(\int_0^\infty e^{-z}g_0(z)\,dz=(1-e^{-\alpha})/\alpha\) using the preceding product estimate, the exponential tail and \(|g_0(y-z)-1|\le.85e^{\Re z-Y}\).

Finally \(q e^{-H(y)}/Z=q e^{-\alpha}+O(1000D^2e^{-Y})\) by the field and denominator bounds. Substitution of the three leading terms and \(d+q=1\) gives the displayed \(B,C\). The total derivative error is below \(10^5D^3e^{-Y}\), allowing for \(|1/Z-1|\le35D^2e^{-Y}/.976\) multiplying the main \(J_0,J_1\) terms. Integrating on the horizontal ray gives the claimed formula for \(f\).

## Global real-part dominance for the high saddle

Write \(r=|\sigma|,\ L=\log(1/r)\ge26,\ \theta=\arg\sigma\ge0\), using conjugation. In the physical half-plane, \(\Re(1-u)\ge0\) implies \(\cos\theta\ge-r\), so \(\theta\le\pi/2+2r\). We have \(|B-1|\le.76 r,\ -1.70<C(0)<-1.65,\ |C'(\sigma)|<6\) for \(|\sigma|\le.011\). Indeed \(I_0=\sum_{j\ge1}(-\alpha)^j/(j\,j!)\); truncation at \(j=6\) at \(\alpha=1/2\) gives the stated real bounds. The differentiated defining integral gives \(|\partial_\sigma I_0|\le e^{.506}/2\), while \(|I_0|\le .506e^{.506}\).

The saddle equation \(e^{-y}S(y)=\sigma\) is the fixed point of
\[
 y\longmapsto L-i\theta+\log S(y)
\]
on the closed disk of radius \(1/2\) about \(L+\log L-i\theta\), with the principal log. On this disk \(|S/L-1|\le[\log L+\theta+.5+2+.060+.76r(L+\log L+3)]/L<.30\). Thus the map displaces the center by at most \(-\log(.7)<.36\). The unit Cauchy disk for \(\epsilon\) stays in the wedge, so \(|S'|\le1.07\). The derivative norm is at most \(1.07/(.7 L)\). Denote the fixed point by \(y_*=Y+iI\), with \(Y\ge28.75,\ |I|\le2.08\). The saddle modulus satisfies
\[
 |A_*|=|S(y_*)|=r e^Y,\qquad Y-2.1\le|A_*|\le Y-1.3 .
\]
Indeed \(|(B-1)y_*|+|C-C(0)|<10^{-8}\), \(|\epsilon|<.060\); the upper bound follows by squaring the two-coordinate upper bound with real part \(Y-1.589\) and imaginary part at most 2.141.

A small-angle refinement is needed where the incoming line meets the real axis. The Cauchy bounds in a unit \(y\)-disk and a \(.01\) spectral disk give
\[
 |\Im\epsilon(Y+iI,\sigma)|\le.060|I|+7|\Im\sigma|
\]
using real symmetry at real arguments and integrating the derivatives. Since \(I+\theta=\arg S(y_*)\),
\[
 |I+\theta|\le\frac{1.061|I|+(.76Y+13)r\sin\theta}{Y-2.1}
 \le .045\theta .
\]
For the final inequality insert \(|I|\le\theta+|I+\theta|\) and \(Y\ge28.75\).

Put \(a=\tan(\theta/2)\) and \(g=1-ia\). If \(\theta>0\), set \(h_0=-I/a\), satisfying
\[
 .955\theta/a\le h_0\le1.045\theta/a,\qquad 1.49<h_0\le2.09 .
\]
For \(\theta=0\), use \(h_0=2\). Start the Mellin contour on the real interval \([0,y_0]\), \(y_0=Y-h_0\), then follow \(y=y_*+g x\) for \(x\ge-h_0\). On this line, unit Cauchy disks lie in the high wedge since \(Y-h_0>26.6\), \(a\le1+2r\), and the wedge's limiting slope is \(9/8\). Thus \(|S'|\le1.07\) along the entire line, giving
\[
 f'(y_*+gx)=\sigma e^{-gx}(1+\kappa(x)),\qquad |\kappa(x)|\le 1.07|g|\,|x|/(Y-2.1)<.058|x|.
\]
In particular the limiting action \(\Phi(y)=\sigma y-f(y)\) has a strict quadratic minimum of its real part along the line at the saddle. Indeed
\[
 \Phi''(y_*)=\sigma[1-S'(y_*)/S(y_*)],\qquad
 \Re[g^2\Phi''(y_*)]>.95r|g|^2 ,
\]
since the argument of \(g\) is \(-\theta/2\).

Along the outgoing ray, divide the directional derivative of \(\Re\Phi\) by \(r\). At \(x=h\in[0,2]\) it is at least \(1-e^{-h}-.083h e^{-h}\), positive for \(h>0\). This uses \(\Re(g\sigma)/r=1\) and
\(\cos(\theta+ah)+a\sin(\theta+ah)\le1\), since \(\theta/2\le\theta/2+ah\le2\pi-\theta/2\). For \(h\ge2\) the lower bound \(1-1.42 e^{-h}(1+.058h)>.7\) suffices. In the incoming outward direction \(x=-h\), \(0<h\le\min(h_0,\theta/a)\), the lower bound on \(d\Re\Phi(y_*-gh)/(r\,dh)\) is \(e^h-1-.083h e^h>0\) since \(h\le2.09\) and \(\cos(\theta-ah)+a\sin(\theta-ah)\ge1\). If \(\theta/a<h\le h_0\), then \(-.045\theta\le\theta-ah<0\), and the lower bound \(.92e^h-1-.083h e^h\) is positive since \(h\ge1.56\). At \(\theta=0\) the incoming comparison simply uses \(e^h-1-.083he^h\).

For the low real interval, the per-label upper log rate including Mellin damping is at most
\[
 H_{\rm up}(s)=-r\cos\theta\, s-[1+(1-|q|)s]e^{-s},\qquad 0\le s\le y_0 .
\]
This is the one-label variation bound of the physical-patch proof, with the distinguished factor contributing \(o(1)\) uniformly on this fixed bounded interval. More explicitly, before taking logs the ordinary factor is bounded by \(1-[1+(1-|q|)s]e^{-s}\), so \((k-1)\log(1-z)/k\le-(1-1/k)z\), including the endpoint where the base vanishes. The pair repulsion is at most one here. The bound increases up to \(y_0\). Its derivative is \(-r\cos\theta+[|q|+(1-|q|)s]e^{-s}\); the positive summand has its minimum at one of the endpoints, each strictly above \(r\). At the upper endpoint this follows from \(e^{-y_0}=r e^{h_0}/|A_*|\), the displayed saddle modulus bound and \(h_0>1.49\).

At the true saddle the integrated formula gives \(f(y_*)=-\sigma[1+(B+\widetilde\epsilon-\epsilon)/A_*]\), where the correction inside the brackets has magnitude less than .044. Therefore
\[
 \frac{\Re[f(y_*)-\sigma y_*]-H_{\rm up}(y_0)}{r}
 \ge e^{h_0}\frac{1+(1-|q|)(Y-h_0)}{|A_*|}-h_0-\cos\theta-.044 .
\]
We used \(I=-a h_0\) and \(\cos\theta+a\sin\theta=1\). The fraction here is at least \(1/2\), since \(h_0\le2.09,\ |A_*|\le Y-1.3,\ ||q|-.5|Y<10^{-8}\). If \(0\le\theta\le1\), then \(h_0\ge1.74\) so the lower bound exceeds .06. If \(1\le\theta\le\pi/2+2r\), then \(h_0>1.49\) and \(\cos\theta\le\cos1\), giving a lower bound above .14. Thus the complete uncontrolled real initial interval is exponentially below the saddle for each fixed nonzero spectral value.

## Passage to the physical integral

For fixed \(\sigma\) the real-plus-ray Mellin path computes the same physical transform, up to the nonzero explicit factors, by the deformation and continuation in the bounded-patch proof. At an intermediate spectral argument \(0\le\theta'\le\theta\), the outgoing damping is \(r\Re(e^{i\theta'}g)>0\), since \(|\theta'-\theta/2|\le\theta/2<\pi/2\). Uniform integrability at infinity also follows directly from the infinite-wedge deletion estimate, which bounds \(|G_k|^{1/k}\) by a fixed constant for \(k\ge1024\) on this high ray. Its explicit one-label factors are bounded by \(1+(1+|d||y|)e^{-\Re y}\) and \(1+|d|e^{-\Re y}\). Since \(\Re(\sigma g)=r\), the part beyond a sufficiently large finite cutoff is exponentially below the saddle and integrable uniformly for large \(k\).

On the remaining fixed compact contour \(f_k\to f\) with all derivatives in the wedge. Its finite-rank saddle \(y_k\to y_*\) is unique and simple in a sufficiently small fixed neighborhood, by the simple limiting Hessian. Modify the central short segments to pass through \(y_k\), leaving their other endpoints fixed on opposite sides of \(y_*\). The two resulting slopes belong to the same respective quadratic descent sectors as \(\pm g\). Taylor expansion and compact convergence of third derivatives give a nonzero leading complete oriented Gaussian contribution of order \(k^{-1/2}\exp[-k\Phi_k(y_k)]\), just as in dense_right_tail_mellin_physical_patch.md. The separated compact contour and both scalar tails are exponentially smaller. All strict estimates for this fixed spectral value persist in a neighborhood, including at boundary points of the original physical disk using the damped integral for continuation.

The prior balanced fixed-aspect cap (blob d6e7cfb9033479b3d021e1e8cffc57985026e2e7, with the boundary extension detailed in dense_right_tail_first_pole_scope.md) handles all sequences \(\sigma_k\to0\). Every other sequence in the compact physical cap has a subsequence with a fixed nonzero limit, handled by the local proof above. In particular any positive radius up to
\[
 \frac{e^{-26}}{2(1+e^{-26})}>2^{-39}
\]
is allowed for \(|1-u|\), since \(\sigma=2(1-u)/[1-2(1-u)]\). The real pole itself is outside the transform's finite domain.
