# A fixed-width first-pole cap at every fixed balanced nonsaturated aspect

Fix \(0<\tau_0\le\tau_1<1\). There are constants \(\delta_0>0\) and \(k_0\), depending only on this interval, such that whenever \(m=n>k\ge k_0\) and \(\tau=k/n\in[\tau_0,\tau_1]\), the literal matching transform has no zero in
\[
          |u|<1,\qquad |1-u|\le\delta_0,\qquad u=kz/(mn). \tag{1}
\]
In particular (1) holds on every sufficiently large \(2k\)-by-\(2k\) board, with one fixed radius independent of \(k\). This replaces a shrinking first-pole cap on bounded balanced aspects by a fixed cap. It does not cover the saturated square or the rest of the natural disk at these fixed aspects.

Use the exact balanced Mellin bridge from BALANCED_FIRST_POLE_MELLIN_LIMIT.md (894e160c1799f57f7233c2f9b9caa9e52012c64d), the exact sector integral from BALANCED_HOLOMORPHIC_CUTOFF.md (69960ae8b3801c834e9a1741bb0a3c2be5830666), and the saddle contours of BALANCED_LINEAR_FULL_DISK.md (506a8ccf2f8c13e235265999c8e297921ae12b57). The new ingredient is a nonperturbative estimate of the sum over trees that retains individual label coordinates. Constants below can depend on \(\tau_0,\tau_1\).

## A positive kernel on the complex label contour

Write \(\beta=1-\tau,\ t=k(1-u)/(\beta-1+u)\). Whenever \(|t|/k\) is small enough, the exact parameters obey
\[
 q=\frac{\beta}{1+\tau t/k},\quad d=1-q,\quad
 \alpha=\frac{\tau^2}{\beta}(1+t/k),\quad
 |q|\le1-c,\quad |d|+|\alpha|\le C,\quad
 \left|d+\alpha-\frac{\tau}{\beta}\right|\le C|t|/k. \tag{2}
\]
The argument of \(\alpha\) can be taken arbitrarily small. Write \(Y=\Re y,\ R=|y|\) on \(|\arg y|<\pi/3\). A label \(a=(s,r)\) has \(0\le s\le1,\ r\ge0\). Its ordinary U density is \(y e^{-(1-s)y}/(1-e^{-y})\), or it has distinguished \(s=1\). Its independent V density is \(y e^{-r y}\). Multiply by the mark \(q^{1_{\{r>s\}}}\) and divide by the resulting mass to define the ordinary and distinguished complex probability measures \(\mu_i\) as in the cited bridge. For large \(Y\), these masses are bounded away from zero, since their corrections to one are \(O((1+Y)e^{-Y})\). All \(|\mu_i|\) are then dominated by the same finite positive measure
\[
 d\nu(s,r)=C[\delta_1(ds)+Y e^{-Y(1-s)}ds]\,Y e^{-Yr}dr.
\]
This uses \(R/Y\le2\). A change of the fixed constant \(C\) is harmless.

Define the symmetric positive kernel and its auxiliary function by
\[
 K(a,b)=R\{[\min(s_b,r_b)-s_a]_++[\min(s_a,r_a)-s_b]_+\},\qquad
 w(a)=e^{-Y s_a}+e^{-Y(1-\min(s_a,r_a))}.
\]
Write \(K v(a)=\int K(a,b)v(b)d\nu(b)\). For large \(Y\),
\[
 K1(a)\le C w(a),\quad
 \int w\,d\nu\le C(1+Y)e^{-Y},\quad
 \int w^2 d\nu\le C e^{-Y},\quad
 \|Kw\|_\infty\le C e^{-Y/2}. \tag{3}
\]
For the first bound, integrate \(R(r_b-s_a)_+\) using the V exponential tail. The converse orientation uses \(R(\min(s_a,r_a)-s_b)_+\) and the U exponential density, giving \(C e^{-Y(1-\min(s_a,r_a))}\); an atom \(s_b=1\) contributes zero here. For the other bounds, \(\min(s,r)\le\min(1,r)\). Integrating \(e^{-2Ys}\) against the ordinary U density and \(e^{-2Y(1-\min(1,r))}\) against the V density each costs \(O(e^{-Y})\); their first powers cost \(O((1+Y)e^{-Y})\). Finally \(K(a,b)\le R[(1-s_b)+r_b]\) since the two directed terms cannot both be positive. The expression on the right has bounded second moment uniformly under \(\nu\), including its atom. Cauchy–Schwarz proves the last assertion of (3).

## Uniform tree sums at arbitrary fixed coupling

The physical pair factor is \(1+f_{ij}=\exp[-\alpha y K(a_i,a_j)/(kR)]\). It has modulus at most one and \(|f_{ij}|\le|\alpha|K(a_i,a_j)/k\). Thus the Kruskal spanning-tree bound in the sector proof applies without a smallness hypothesis on \(\alpha\).

For any fixed \(\kappa>0\), consider rooted attached branches whose edges have positive weight \(\kappa K/k\), summed over all unused site labels and integrated against their individual total variations. A majorant, starting from zero and iterating to increasing depths, is
\[
                   A_{j+1}=\kappa K e^{A_j},\qquad A_0=0. \tag{4}
\]
Indeed each vertex reached by an edge has an unordered set of children; allowing repeated site labels and independent copies of their coordinates only enlarges the sum. Ordering children and dividing by their factorial gives the exponential. The at most \(k\) choices for the new label absorb the \(1/k\) per edge. The fixed external parent in (4) is not counted as a new label.

There is a uniform bound for the monotone limit in (4) for every fixed \(\kappa\), provided \(Y\) is sufficiently large. Since \(0\le w\le2\), \(e^{D w}\le1+C_D w\). Choose \(D> e\kappa C\) with the first constant in (3). Then
\[
 \kappa K e^{1+Dw}\le e\kappa C w + C_{\kappa,D} e^{-Y/2}\le1+Dw
\]
for sufficiently large \(Y\). This supersolution bounds all iterates. The limit \(A\) satisfies (4) by monotone convergence, and then \(A\le\kappa e^{1+2D}K1\le C_\kappa w\).

Write \(w_P\) for the integrated connected-graph activity on a specified subset \(P\), \(|P|\ge2\), in the exact disjoint-polymer partition \(\Psi\). Absolute rooted tree sums give
\[
 \max_i\sum_{P\ni i}2^{|P|-1}|w_P|\le C(1+Y)e^{-Y}=:\zeta,\qquad
                  \sum_{|P|\ge3}|w_P|\le C k e^{-Y}. \tag{5}
\]
For the first bound, fix the root site and sum at least one attached branch, giving \(\int(e^A-1)d\nu\); increasing \(\kappa\) to \(2|\alpha|\) pays the size factor. For the second, every tree with at least three vertices has a root choice of degree at least two. Sum over all such choices at the cost of overcounting. Its remaining branches contribute at most \(\int(e^A-1-A)d\nu\le C\int w^2 d\nu\) per root site. This is where the factor \(1+Y\) is saved for all connected activities above two sites.

For clarity, scale every polymer activity by an auxiliary \(v\). By (5), on \(|v|\le1/(4\zeta)\) the usual one-site deletion identity has ratios of distance at most \(1/4\) from one, inductively using a bound 2 for each of the other deleted-site inverse ratios. It gives a holomorphic logarithm of \(\Psi(v)\) bounded by \(Ck\) there. Its first coefficient is \(\sum_P w_P\). Cauchy's inequality at this radius, which tends to infinity with \(Y\), bounds the higher coefficients at \(v=1\) by \(Ck\zeta^2\). Thus
\[
                  \log\Psi(1)=\sum_{|P|=2} w_P+O(k e^{-Y}), \tag{6}
\]
using \( (1+Y)^2 e^{-2Y}=O(e^{-Y})\). The logarithm is analytic in \(y,t\) on the indicated large-height sector; the branch is also fixed by the site ratios or by continuation in \(v\).

## The exact leading dimer coefficient

For one edge use \(|e^{-z}-1+z|\le |z|^2/2\) at \(\Re z\ge0\). The integral of \(K(a,b)^2\) against two dominating measures is \(O((1+Y)e^{-Y})\). Indeed bound each squared directed term by \(R^2(r_b-s_a)_+^2\), integrate V first to obtain \(C e^{-Y s_a}\), and then integrate U. The orientations are exclusive. After summing all edges, the total error in taking the linear pair term is \(O((1+Y)e^{-Y})\), because of its \(1/k^2\) factor.

For two ordinary labels the exact marked expectation of one directed length times \(y\), in the complex contour coordinates, is
\[
 I(y)=\int_0^y
 \frac{(e^z-1-dz)[e^{y-z}-1-d(y-z)]}{(e^y-1-dy)^2}\,dz
                      =e^{-y}[y+O(1)]. \tag{7}
\]
For the first factor in the integrand, the marked mass with U expired by \(z\) subtracts \(d z/(e^y-1)\) from the unmarked cumulative distribution. The other is the marked probability of joint U,V survival at \(z\). Its subtraction is \(d(y-z)/(e^y-1)\). Dividing each by its full marked mass and integrating over the common time gives (7), either first for real parameters and then by holomorphy or directly along the segment \(z/y\in[0,1]\). For the bound expand the numerator product. Its leading integral is \(y e^y\). Each mixed term integrates to \(O(e^Y)\), using \(\int_0^y|(1+dz)e^{-z}dz|\le C\) and its reflected form; the polynomial term is \(O((1+Y)^3)\). Dividing by the squared denominator proves the uniform sector estimate. Edges incident to the distinguished label need only the absolute \(O((1+Y)e^{-Y})\) bound from (3); there are \(k-1\) such edges, each with the physical \(1/k\) prefactor.

Use the two directions per ordinary unordered edge in (6)–(7). The complete conditional factor \(G\) is the product of \(\Psi\), \([1-(1+dy)e^{-y}]^{k-1}\), and \(1-d e^{-y}\). The branch \(G=\exp[-k e^{-y}D(y)]\) therefore obeys
\[
                         D(y)=(d+\alpha)y+O(1+(1+Y)/k). \tag{8}
\]
In detail the ordinary pair term in \(D\) has coefficient \(\alpha(k-1)(k-2)/k^2\) multiplying \(y\), while the ordinary single-label contribution has coefficient \(d(k-1)/k\). The errors in the logarithms of the explicit factors are \(O((1+Y)^2 e^{-Y})\) in \(D\). Estimate (8) holds uniformly in the full sector at all sufficiently large heights and sufficiently large \(k\); it does not require \(Y\le k\).

## Transfer to the physical saddle

By (2), \(d+\alpha\) lies as close as desired to the positive number \(\tau/\beta\), uniformly bounded above and below on the aspect interval, after fixing the upper cap on \(|t|/k\). In the smaller sector \(|\arg y|\le0.95\), large \(Y\), (8) gives \(\Re D\asymp|D|\asymp1+Y\). Sector Cauchy disks of radius \(cY\) give \(D'=d+\alpha+O(1/Y+1/k)\) and the required second and third derivative bounds. In particular \(U=D-D'\) retains positive real part and its argument at bounded imaginary height is \(O(|t|/k+1/Y+1/k)\). All constants here may depend on the initially fixed compact interval.

These are precisely the inputs to the balanced saddle proof. More explicitly its contraction is now taken about \(L+\log(1+L)-i\arg t\), \(L=\log(k/|t|)\). The outgoing ratio \(|D(y_*+h)/U(y_*)|\) is bounded by \(C(1+|h|/\Re y_*)\); on the incoming horizontal segment the real part of that ratio is bounded below and the bounded-height arguments are small. The bounded-displacement reference error has zero value and first derivative at the saddle and size \(C|t||h|^2/Y\), since \(D'=O(1)\), \(U\asymp Y\). The exact contour-integral representation exists throughout the \(y\) sector even below the height where (8) is used: one may use the unnormalized coordinate measures there. Each \(r>1\) tail is equivalently an atom at infinity of mass \(e^{-y}\), which also proves regularity of the complete \(G\) at the origin. On the real initial path \(|G(y)|\le(1-e^{-y})^{k-1}\), since the V rate after the exact balanced normalization is one and the physical mark has modulus at most one. Thus all the two-ray decay estimates and the Gaussian relative error \(O(|t|^{-1/2})\) of 506a8ccf apply for large fixed \(T_0\le|t|\le c k\), on the physical angular sector determined by \(|u|<1\). First choose the lower saddle height large enough, then decrease \(\delta_0\) to ensure that height. For bounded \(|t|\le T_0\), the compact-aspect Mellin profile from 894e160c gives nonvanishing uniformly for all large ranks; the physical sector has \(\Re t\ge-O(T_0^2/k)\). The rational normalizations are nonzero inside the physical disk, giving (1).
