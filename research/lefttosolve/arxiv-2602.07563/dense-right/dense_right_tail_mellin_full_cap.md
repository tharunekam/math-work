# A full balanced physical first-pole cap of radius \(1/202\)

For all sufficiently large \(k\) on the \(2k\)-by-\(2k\) board, the physical transform is nonzero whenever
\[
 |u|\le1,\qquad 0<|\sigma|\le \tfrac1{100},\qquad
 \sigma=(1-u)/(u-1/2).
\]
In particular, \(0<|1-u|\le 1/202,\ |u|\le1\) is covered. The numerator at the excluded real pole is nonzero by the prior fixed-pole result. The new conclusion fills the entire two-dimensional region between the smaller cap of width \(1/20002\) and the previous natural-circle arc. The proof uses argument counting around one compact annular sector.

Let \(r_0=10^{-4}, r_1=.01\), and consider \(\mathcal A=\{r_0\le|\sigma|\le r_1,\ \Re\sigma\ge-3|\sigma|^2/4\}\). Its second condition is exactly \(|u|\le1\). Its interior is simply connected. Its boundary comprises the two arcs of the natural circle, the angular interval at \(r_0\), and the angular interval at \(r_1\). The \(r_0\) boundary is covered by dense_right_tail_mellin_middle.md (76b44b06a5ab4ca8b31f6e3b3608333c7ad44c09) and the natural-circle intervals are covered by dense_right_capgrid_bridge.md (589fb3bf13a01e491fd501b88ff03438380b3836). The construction below covers \(r_1\), then counts zeros inside.

## The outer angular interval

Use \(a=\tan(\arg\sigma/2)\), \(n=(1-a^2+2ia)/(1+a^2)\), \(\sigma=r_1n\) on the upper half. The natural circle ends at \(a=\sqrt{(1+.75r_1)/(1-.75r_1)}\), between 1 and \(129/128\). The checker uses all 129 dyadic closed intervals of width \(1/128\) between zero and \(129/128\).

Each interval selects a binary64 trial scalar center \(y_c\). With \(b=\sigma e^{y_c}\) it bounds \(d=|S(y_c)-b|\) and \(M=\sup|S'|\) on \(|y-y_c|\le s=.18\), where \(S=e^y f'\) is the actual holomorphic limiting slope. It anchors every canonical field evaluation to zero coupling, exactly as in the existing natural-circle proof. For \(p=.035\) the test \(|b|p(1-p)-Mp-d>0\) certifies a unique simple saddle inside \(|y-y_c|<p\), including at finite large \(k\) by compact derivative convergence. The bounded-interval comparisons use the same scaled one-field and holomorphic derivative enclosures as the natural-circle computation.

Use \(g=1+i\Im(y_c)/2\) and follow the real segment ending at \(\Re(y_c)-2\), then the line \(y=y_c+gx,\ x\ge-2\). For \(\Phi=\sigma y-f(y)\) the natural-circle Hessian comparison gives \(|\Phi''/\sigma-B_0|\le D\) on the entire radius-\(.18\) disk, where \(B_0=1-1/b\) and
\[
 D=\frac{\sup|S'-1|+d+Ms}{|b|(1-s)}+\frac{s|B_0|}{1-s}.
\]
The checked normalized curvature lower bound is
\[
 \frac{\Re(g^2 n B_0)}{|g|^2}-D-\frac{2p|B_0|}{|g|/8}>0 .
\]
This proves strict quadratic descent on both central chords from the finite saddle to \(y_c\pm g/8\). It also gives \(\Re(g^2\Phi_k'')>0\) throughout the whole disk for all sufficiently large \(k\).

On the compact line beyond the central chords the checker directly bounds the signed normalized slope \(\Re[g(e^{-y}S/r_1-n)]\), with adaptive closed subdivisions on both sides and with a chosen finite endpoint satisfying \(Y\ge24\). Beyond that endpoint use the high-height bound \(|S|\le1.02|y|+7\) and positive Mellin damping, as in the existing arc proof. The entire straight contour is inside the conditional wedge because its real intercept exceeds 4 and \(|\Im g|<1.125\). For the initial real segment the increasing per-site upper log rate
\[
 U(t)=-\Re(\sigma)t-[1+(1-|q|)t]e^{-t}
\]
is used up to \(t=L=\Re y_c-2\). Monotonicity follows by bounding \((|q|+(1-|q|)t)e^{-t}\) below by \(r_1\) at each endpoint, since its minimum is attained there. The checker lower-bounds the saddle action from the enclosed value of \(e^{y_c}f(y_c)\) and its certified displacement error, as in the existing arc proof. This lower bound strictly exceeds \(U(L)\). The finite-rank estimates, compact tail and integrable infinite tail follow from the conditional theorem and local normal convergence. All points on this compact outer angular interval therefore have the uniform oriented Gaussian formula. Reflection covers the lower half.

The four runs all exited zero. The minimum Rouché, curvature, compact-ray, initial-action and infinite-ray margins across them exceeded .03930, .01064, .001247, 1.5329 and .94213.

## Identification of the finite saddle on the closed boundary

On each computed cell the strict rotated Hessian bound applies throughout the radius-\(.18\) disk, and not only at the saddle. Consequently \(\Phi'_k\) is injective on this disk. For two points subtract their values and factor out their displacement: the rotated mean of \(\Phi_k''\) on the connecting segment has positive real part. There is therefore at most one critical point there. Whenever two adjacent trial centers differ by less than \(.18-.035\), the first cell's actual root lies in the next uniqueness disk at their common spectral point. They agree there and in a neighborhood by the implicit function theorem. This test also applies to the two conjugate outer cells meeting on the real axis.

The separate seam checker recreates exactly the binary trial centers of the outer and natural-circle sweeps. It obtains maximum adjacent center distances .019084 and .031277, respectively, including the conjugate outer join. It includes every natural-circle cell whose outward-enclosed frequency interval meets \(r_1\) or \(r_0\). At \(r_1\) the distance to the outer angular center is below .010798. At \(r_0\) the distance from the natural-circle center to \(L_0+\log L_0-i\arg\sigma\), \(L_0=\log(10000)\), is below .19825. This places the old radius-\(.035\) saddle in the radius-\(.5\) disk of the smaller-cap contraction. For finite \(k\) there is still a unique zero in that latter disk, by uniform convergence and Rouché on its boundary (the strict limiting contraction maps it strictly inside, and the logarithmic equation exhausts all roots on the disk). The lower joins follow by symmetry. The centers of the smaller-cap contractions vary continuously with the angle, with a uniform positive gap to their outer disk boundary. Their finite saddles therefore glue along that whole inner boundary as well.

Thus a single-valued \(y_k(\sigma)\) is defined along the entire closed boundary for all sufficiently large \(k\); all assertions hold on local neighborhoods as well. The normalized scalar log \(f_k=k^{-1}\log G_k\) is single-valued on the relevant common wedge and spectral disk, by the coherent site-deletion logs of the conditional theorem. Therefore \(k[f_k(y_k,\sigma)-\sigma y_k]\) has a single-valued continuous value around the boundary.

## The oriented Gaussian and argument count

For each cell the leading coefficient of the scalar Mellin integral is \(\sqrt{2\pi/k}/h_k\), where \(h_k^2=\Phi_k''(y_k)\) and the sign is fixed by \(\Re(g h_k)>0\). Indeed \(h_k=\sqrt{g^2\Phi_k''(y_k)}/g\) with the principal square root; this is the left-to-right oriented Gaussian evaluated on the two central half-rays. The projected curvature places the numerator square root in \(|\arg|<\pi/4\). Adjacent preferred signs agree. On the upper boundary, the directions from the natural-circle and inner-cap arguments lie between arguments \(-\arctan(1.12)\) and zero, and the outer check allows the wider numerical interval \([-\arctan(1.12),.01]\). Two such directions differ by less than \(\pi/2\), so they cannot belong to opposite open quadratic descent sectors of the same Hessian. The same argument applies after conjugation on the lower half. At the real joins the inner direction is real; the first outer center and its conjugate have imaginary parts below .01 in magnitude by the seam bound on their distance. It follows that \(h_k\) is continuous and nonvanishing about the entire loop. Also \(|\arg h_k|<\pi/4+\arctan(1.12)<1.63\) on the loop, so its winding is zero.

The Mellin integral \(I_k(\sigma)\) itself is holomorphic on a neighborhood of the annular sector: the upper and lower damped continuations agree with the positive-real-axis integral on their overlapping positive sector. The finite-\(k\) contour rotations and nonzero beta and physical factors are those of dense_right_tail_mellin_physical_patch.md. In particular this annular sector omits all nonpositive-real beta singularities. Uniformly about its compact boundary we now have
\[
 I_k(\sigma)=\exp\{k[f_k(y_k,\sigma)-\sigma y_k]\}\,
 \frac{\sqrt{2\pi/k}}{h_k(\sigma)}[1+O(k^{-1/2})].
\]
Uniformity follows from a finite cover by strict central Gaussian estimates, uniformly bounded third derivatives and separated scalar tails. The exponential has zero winding by its coherent exponent. The Gaussian factor has zero winding by the preferred-root argument. The relative error loop lies in a disk centered at one with radius less than one for large \(k\). Hence \(I_k\) has zero winding. Its argument principle gives zero zeros in the annular sector. The previous smaller cap handles \(|\sigma|<r_0\), including sequences on \(|u|=1\) converging to the first pole.

## Reproduction

Use dense_right_capgrid_field.cpp (893b31d6830fc7ff3025e9d230d7218c39055a98), dense_right_capgrid_derivative.hpp (431d9a3eb34d291453131456313feeb53f4d08d0) and dense_left_outer_cert.cpp (b6219bdb858f3e78f1e15a0834672c62f004ec8e) with the two new programs.
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_angle.cpp -o dense_right_tail_mellin_angle
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_seams.cpp -o dense_right_tail_mellin_seams
./dense_right_tail_mellin_angle 512 0 .25 32
./dense_right_tail_mellin_angle 512 .25 .5 32
./dense_right_tail_mellin_angle 512 .5 .75 32
./dense_right_tail_mellin_angle 512 .75 1.0078125 33
./dense_right_tail_mellin_seams
~~~
The source for the natural-circle sweeps is 2dd1cb471781c87867a2eb04020996700aecaf2f and their complete successful stdout is 2099e3c9a6d89555962f1ac42a6fb49103d6539c. The smaller-cap proof and replay are indexed by 6a18fea78e8ea47bdf82e5d9d8039b26a57f554e. Only the balanced fixed-aspect board is concluded here.
