# Recovering the straight quantile interval at the natural pole

Use the complex time saddle of dense_right_pole_pressure.md, with δ=2−v, d=v−1, q=exp(−dT), ε=E(0), and x(t)=1−X(t). There exists η>0 such that whenever
\[
       0<|\delta|<\eta,\qquad |\arg\delta|\le\pi/2,
\]
the physical pressure branch has a regular fixed-interval profile on every real spatial coordinate \(0\le x\le1/2\). Specifically there is an analytic inverse time \(t=t_v(x)\) of the extended time orbit on a neighborhood of this segment, with \(t_v(0)=0,\ t_v(1/2)=T\), and \(X,Y,E,D\) nonzero there. The inverses vary holomorphically in v locally, including at boundary directions. This includes the part of the natural circle sufficiently close to its positive pole. No uniform norm-four estimate holds in this chart as δ→0. The theorem concerns the limiting saddle; it supplies no uniform finite-rank Gaussian descent on its own.

## The inner quantile map

Scale \(x=\varepsilon\xi\), \(E=\varepsilon e\), leaving \(Y,D\) unscaled. In complex time their ODE reads
\[
 \xi'=Ye,\quad Y'=(1-\varepsilon\xi)D,\quad
 e'=(v-Y)e,\quad D'=(1-\varepsilon\xi-v)D,
 \qquad(\xi,Y,e,D)(0)=(0,1/2,1,1/2).
\]
At δ=ε=0 the entire limiting solution has \(D=e^{-t}/2,\ Y=1-e^{-t}/2,\ e=\exp(t+(1-e^{-t})/2)\). On \(z=e^t\) in the half-plane \(U=\{\Re z>1/2\}\), with t=Log z, its inner quantile is
\[
 \xi=H(z)=\sqrt e\int_1^z (1-1/(2w))e^{-1/(2w)}\,dw .              \tag{1}
\]
By local analytic ODE dependence, \(H_\delta(z)=x(\log z)/\varepsilon\) converges to H uniformly with derivatives on compact subsets of U. To justify this on a whole compact, enclose the corresponding logarithms and 0 in a fixed closed disk of the t-plane. The limiting flow is entire and bounded on the enlarged disk, so successive complex-time ODE continuation on finitely many smaller disks gives existence and uniform closeness for sufficiently small δ,ε. Equivalently one may bootstrap the first-order integral equation along straight radial segments on this disk, using the bounded elementary polynomial vector field and Gronwall.

The image H(U) contains the entire closed right half-plane. For the proof put \(1/(2z)=p+ib\), so \(0<p<1\) and \(b^2<p(1-p)\) in U. Then
\[
 \Re(H'(z)/\sqrt e)=e^{-p}[(1-p)\cos b-b\sin b]>0.
\]
Indeed the bracket is at least \((1-p)(1-b^2/2)-b^2\ge (1-p)(1-p-b^2/2)>0\). Integrating the derivative along a chord proves injectivity. On the upper part of the boundary \(z=1/2+iy,\ y>0\), one has \(b<0\) and \(\Im H'(z)=\sqrt e e^{-p}[-(1-p)\sin b-b\cos b]>0\). Thus \(\Re H(1/2+iy)\le H(1/2)<0\), also on the lower boundary by conjugation. At infinity
\[
 H(z)=\sqrt e\,[z-\log z+C+O(1/z)]                                \tag{2}
\]
uniformly on the closed half-plane. This follows by integrating the Laurent expansion of H′ with the principal logarithm. A bounded sequence of image points consequently has bounded preimages. If the image points lie in the closed right half-plane, their preimages cannot approach the boundary of U, by the strict boundary inequality. Hence the intersection of H(U) with the closed right half-plane is relatively closed as well as open and contains H(1)=0. Connectedness proves the claim.

Fix any A>1 for now. The targets \(w=x/\varepsilon\) with \(0\le x\le2A|q|\) lie at vanishing distance from a fixed compact right half-disk of radius e.g. \(6\sqrt e A\), since \(q/\varepsilon\to2\sqrt e\) and \(\arg\varepsilon=\arg\delta+o(1)\). They therefore belong to a compact subset of H(U). Choose a bounded smooth neighborhood V of that half-disk with closure in H(U). On V the maps \(H_\delta\circ H^{-1}\) converge to the identity. Rouché on its boundary supplies exactly one simple inverse for every target in a fixed small neighborhood of the half-disk, analytic in the target and locally in δ. The resulting times converge to \(\log H^{-1}(w)\) uniformly there. They have nonzero \(E,Y,D,X\): on the compact preimage the scaled E tends to the nonzero exponential e, D and X have nonzero limits, and Y tends to \(1-1/(2z)\ne0\).

## The outer inverse

Put \(L=\Re T,\ \omega=T/L,\ \kappa=\Re(d\omega)\). Along \(t_s=\omega s\) the sector proof gives \(a=1-Y=O(e^{-\kappa s})\). Substituting \(E=(q/2)e^{dt}\exp(-\int_t^T a)\) into \(x'=YE\) and integrating gives the uniform bound
\[
       x(t_s)=\frac q{2d} e^{d t_s}+O(|q|(1+s)).                    \tag{3}
\]
This bound also holds on every disk \(|t-t_s|\le B\), \(M\le s\le L\), with \(e^{dt}\) replacing \(e^{dt_s}\) and a B-dependent constant, if M is sufficiently large for fixed B. Here are details of the continuation needed to use these complex disks. The equations for \((a,D,x,E)\) are polynomial. At a segment center \(a,D=O(e^{-\kappa s})\) and \(x,E=O(1)\). The comparison flow with initial a=D=0 and the same initial x,E is entire: at displacement j it has \(E=E_s e^{dj}\), \(x=x_s+(E_s/d)(e^{dj}-1)\). It is uniformly bounded on the enlarged disk of radius B+1. Analytic ODE dependence and Gronwall on this fixed disk therefore give \(a,D=O_B(e^{-\kappa s})\) there for sufficiently large M. The local analytic continuations agree on the overlapping disks since the centers are on a common straight segment and the overlaps meet it. The exact E equation now gives on each disk \(E=(q/2)e^{dt}[1+O_B(e^{-\kappa s})]\), using the established formula at its center. Thus the derivative of the error in (3) is \(O_B(|q|)\) throughout the disk, proving (3) there. In particular the relative error compared with \((q/2d)e^{dt}\) is \(O_B((1+s)e^{-\kappa s})\).

For a positive real \(x\in[A|q|,1/2]\) set
\[
         t_0=T+\log(2dx)/d .
\]
Here \(\log(2dx)=\log(2x)+\log d\). The imaginary part of both t₀ and T is bounded independently of A since \(|\delta|L\to0\). Moreover \(\Re(dt_0)=\log(2|d|x/|q|)\ge\log A\) for all small δ, and \(\Re t_0\le L+o(1)\). Thus one fixed B (e.g. 10) covers all the disks \(|t-t_0|\le1/10\) in the preceding union, with centers of real part at least \(\log A-O(1)\). Choose A so large that the relative error in (3) on these disks is smaller than the positive minimum required by Rouché on \(|j|=1/10\) for \(e^{d j}-1\), uniformly for d near 1. Since \((q/2d)e^{dt_0}=x\), this proves that \(x(t)=x\) has a single simple inverse root there. Local choices agree by uniqueness, and at \(x=1/2\) the root is T since \(t_0=T+\log(d)/d=T+o(1)\).

Along these inverse points, Y is nonzero by the disk estimate for a, X is the exact positive number 1−x, and E,D are nonvanishing since both obey homogeneous scalar linear equations with nonzero initial values. These properties persist on a neighborhood of the inverse path.

## Gluing and the pressure equations

For \(A|q|\le x\le2A|q|\), (2) gives
\[
 \log H^{-1}(w)=\log(w/\sqrt e)+O((\log A)/A)
\]
uniformly for the limiting targets in the closed right half-plane. Indeed (2) first gives \(H^{-1}(w)=w/\sqrt e+O(\log|w|)\); the logarithms are compatible because these targets stay away from the negative real axis. The same estimate with an additional o(1) holds for the actual nearby targets by compactness, with A fixed before δ→0. In this window \(d t_0=\log(2dx/q)\) with its principal logarithm, as \(\Im(dT)=-\arg\delta+o(1)\). Also \(2d\varepsilon/q\to1/\sqrt e\). It follows that \(t_0=\log(w/\sqrt e)+o(1)\). Increase A if necessary so that the inner and outer centers differ by less than 1/20, then decrease η. The inner inverse lies inside the uniqueness disk of the outer inverse. At x=0 the inner inverse gives t=0. All local inverses therefore glue to the claimed analytic profile, with analyticity on neighborhoods by the holomorphic implicit function theorem.

Finally define \(y(x)=Y(t_v(x))-1/2\). The differential identities and endpoint data imply
\[
 X-E=v\int_x^{1/2}\frac{dz}{Y(z)},\qquad
 Y-D=v\int_0^x\frac{y'(z)}{1-z}\,dz.
\]
The first integral of the four-field flow vanishes at the initial endpoint, hence \((X-E)(Y-D)=v(X+Y-3/2)\). As v is near 2 and nonzero this recovers precisely \(y=x+vfg\) on the straight interval. The ratio \(dt_v/dx=1/(YE)\) consequently gives \(\beta=1/(2YE)\) for the original uniform label coordinate r=2x. This identifies the saddle in the same variables as the physical contour estimates.
