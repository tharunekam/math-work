# Analytic continuation of the balanced limiting pressure across the left half disk

For \(m=n=2k\), the limiting physical log-pressure germ of DENSE_BALANCED_LIMIT_ODE.md and DENSE_LIMIT_INTEGRAL_EQUATION.md has a single-valued analytic continuation to an open neighborhood of the closed left half disk \(\Re u\le0, |u|\le1\). The statement includes the purely imaginary boundary points \(u=\pm i\); the physical finite-rank transform is not asserted to be zero-free throughout that half disk.

Put \(v=2u,\,x\in[0,1/2],\ s=1/2-x,\ X=1-x,\ a=1/2+x,\ w=xs\). Write the unknown in (1) of the fixed-interval note as \(y=x+h\), with \(\|h\|=\sup|h|/w\). At the reference \(h=0\), let \(f_0=-\log a,\ g_0=-\log X\); for arbitrary h let
\[
 U_h=\int_x^{1/2}\frac{h(r)}{a(r)[a(r)+h(r)]}dr,\qquad
 V_h=\int_0^x\frac{h(r)}{X(r)^2}dr .
\]
Then \(f=f_0-U_h,\quad g=g_0+h/X-V_h\). Splitting the term \(vf_0 h/X\) off the fixed point yields the equivalent map
\[
 h\ \longmapsto\ \frac{v}{1-vf_0/X}\left[
 f_0(g_0-V_h)-U_h(g_0+h/X-V_h)\right].                                  \tag{1}
\]
On the full closed set \(\Re v\le0, |v|\le2\), its scalar multiplier has modulus at most
\[
                       C(x)=\frac{2}{\sqrt{1+4(f_0/X)^2}} .                 \tag{2}
\]
Indeed \(|1-vf_0/X|^2\ge1+|v|^2(f_0/X)^2\), and the resulting quotient increases with \(|v|\).

Use the closed ball \(\|h\|\le4\). On it \(a-4w>0\) since \(a-4w=1/2-x+4x^2\ge7/16\). Define the five continuous averages (by endpoint limits)
\[
 F=f_0/s,\quad G=g_0/x,\quad
 U=s^{-1}\int_x^{1/2}\frac{w}{a(a-4w)}dr,\quad
 U_1=s^{-1}\int_x^{1/2}\frac{w}{(a-4w)^2}dr,\quad
 V=x^{-1}\int_0^x\frac{w}{X^2}dr .
\]
Let \(S=s/X,\ B=G+4(S+V)\). Direct absolute bounds in (1) give the following sufficient inequalities, all strict for every x:
\[
 \begin{split}
 C[F(G+4V)+4UB]&<4,\
 C[FV+U_1B+4U(S+V)]&<1,\
 4CSU&<1.
 \end{split}                                                               \tag{3}
\]
The first line is the ball-invariance bound divided by w. For the second, note that \(|U_h-U_{\tilde h}|\le s U_1\|h-\tilde h\|\), \(|V_h-V_{\tilde h}|\le xV\|h-\tilde h\|\), and \(|g|\le x B\). It bounds the Lipschitz constant in the stated norm. The last line guarantees that the original pressure denominator \(X-v f\) is nonzero, by comparing the perturbation \(v U_h\) to \(X-vf_0\).

The deterministic certificate check_dense_limit_left_contraction.py, immutable 4a2d82e562cc3396ed294ad46c0360c8b5ce0eba, verifies (3) over the full continuous interval. It partitions x and a quadrature variable t each into 1024 equal closed intervals. For the right averages set \(r=x+ts\), and for the left averages \(r=tx\), so the averages are integrals on t from zero to one with no small endpoint denominators. Both maps are coordinatewise increasing. On a continuous rectangle with \(r\in[l,h]\) enclose \(w(r)\le\min(1/16,h(1/2-l))\), \(a(r)\in[1/2+l,1/2+h]\), and \(X(r)\ge1-h\). These bounds integrate each average from above, plus F from below for (2). All enclosures round outwards on an integer scale \(2^{44}\); the actual comparisons square positive quantities and use integers only. The largest enclosure bounds, divided by the right-hand sides in the three lines, are respectively below 0.990, 0.995 and 0.282. The printed decimals summarize the check; only its integer strict inequalities enter the proof.

The analytic map (1) is therefore a strict uniform contraction on a closed Banach ball for the whole specified parameter set. All inequalities have strict uniform slack by compactness, so they persist on an open neighborhood of that set. Its analytic fixed point is the pressure branch identified at zero in the earlier integral-equation proof. The last line of (3) permits using its pressure derivative formula on this neighborhood. One may take a simply connected convex small thickening of the half disk for its primitive. Consequently an obstruction to analytic continuation of this limiting germ cannot be produced merely by moving within the left half disk. This argument does not control other possible contributions to the actual large-rank complex integrals or isolated finite-rank zeros.
