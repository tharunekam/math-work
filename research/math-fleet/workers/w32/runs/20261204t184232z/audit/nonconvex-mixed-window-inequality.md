# Sharp norm-image volume for nonconvex, correlated mixed-signature windows

Status: ordinary geometric proof; not Lean-verified and not an upstream submission. This note addresses the specific proposal of using unions of many hyperbolic boost sectors or correlated auxiliary masks to shrink the archimedean norm image. The result is about Lebesgue measure of a continuous image. It is not a lower bound for the number of discrete arithmetic distances.

## 1. A sharp split-plane inequality via a cyclic coupling

For bounded nonempty planar sets U,V define
\[
 D(U,V)=\{(x-u)(y-v):(x,y)\in U,\ (u,v)\in V\}.
\]
Write A=area(U), B=area(V), and let a,b be the diameters of their horizontal projections. For a,b>0 put
\[
 L(a,b)=\begin{cases}
 (a-b)/(\log a-\log b),&a\ne b,\\
 a,&a=b.
 \end{cases}
\]
For compact U,V of positive area,
\[
 \boxed{\displaystyle
 |D(U,V)|\ \ge\ \frac{L(a,b)}2
       \left(\frac Aa+\frac Bb\right)
 \ \ge\ \sqrt{AB}.}
 \tag{1}
\]
The same statement holds for bounded Lebesgue-measurable sets of positive area with Lebesgue outer measure on the left. If either area vanishes, the universal bound by \(\sqrt{AB}\) is trivial. In (1), vertical projection diameters can be used instead by symmetry.

The image measure, rather than only the difference between its largest and smallest values, is controlled. Arbitrary translations, disconnected projections, holes, and nonconvex unions of sectors are allowed.

### Fiber inequality, including gaps in either projection

First work with compact sets, so all fibers and the image are compact. Let
\[
 I=[c_U-a/2,c_U+a/2],\qquad J=[c_V-b/2,c_V+b/2]
\]
be the horizontal projection hulls. Put
\(f(x)=|\{y:(x,y)\in U\}|\) and
\(g(u)=|\{v:(u,v)\in V\}|\), taking zero on empty fibers. For every x in I and u in J,
\[
 |x-u|\,[f(x)+g(u)]\le |D(U,V)|.
 \tag{2}
\]

If both fibers are nonempty, the image contains
\((x-u)(U_x-V_u)\). The one-dimensional Brunn–Minkowski inequality gives \(|U_x-V_u|\ge f(x)+g(u)\), including nonempty zero-measure fibers. If x=u, (2) is immediate.

If U_x is nonempty but V_u is empty, there is an endpoint u' of J with \(|x-u'|\ge|x-u|\). Since V is compact its projection contains u'; pick any point (u',v') of V. The image contains the scaled translate \((x-u')(U_x-v')\), of length \(|x-u'|f(x)\), proving (2). If U_x is empty but V_u is nonempty, use the farther endpoint x' of I and one point of U over x'; then the image contains a scaled translate of V_u. If both fibers are empty, (2) is zero on the left.

This endpoint step is essential: simply applying Brunn–Minkowski to an empty fiber would be incorrect.

### Coupling the horizontal variables

Let c=c_U-c_V. Suppose first that \(|c|<(a+b)/2\). Set
\[
 t=\frac12+\frac{c}{a+b},\qquad 0<t<1.
\]
For uniform \(s\in[0,1)\), couple the variables by
\[
 x=c_U+a(s-\tfrac12),\qquad
 u=c_V+b(\{s+t\}-\tfrac12),
 \tag{3}
\]
where braces denote fractional part. Each marginal is uniform on its interval. On \(0\le s<1-t\), \(x-u\) is negative, with endpoint limits
\[
 -a(1-t),\quad -b(1-t).
\]
On \(1-t\le s<1\), it is positive, with endpoint limits
\[
 bt,\quad at.
\]
These identities follow by substituting \(c=(a+b)(t-1/2)\) in (3). Within each segment the separation changes linearly. Therefore
\[
 \int_0^1\frac{ds}{|x-u|}
 =2\int_0^1\frac{dz}{(1-z)a+zb}
 =\frac2{L(a,b)}.
 \tag{4}
\]
For a=b, the gaps on the two segments are respectively \(a(1-t)\) and \(at\), and (4) remains exactly \(2/a\).

If \(c\ge(a+b)/2\), including the touching case, use the same-order coupling \(x=c_U+a(s-1/2)\), \(u=c_V+b(s-1/2)\). At touching, \(x-u\) ranges linearly between b and a and is positive. When the intervals are farther apart, the gap increases everywhere. Hence the integral in (4) is at most \(1/L(a,b)\). For \(c\le-(a+b)/2\) the signs reverse and the same argument applies, still with a bound \(1/L(a,b)\). This treats both touching and both disjoint cases without a degenerate cyclic interval.

Integrating (2) after division by the nonzero gap in these couplings gives
\[
 \frac Aa+\frac Bb
   =\int_0^1(f(x)+g(u))\,ds
   \le\frac{2|D(U,V)|}{L(a,b)}.
\]
This proves the first part of (1). The logarithmic mean satisfies
\[
 L(a,b)=\int_0^1 a^z b^{1-z}\,dz\ge\sqrt{ab}
\]
by Jensen, including continuity at equality. AM–GM then gives
\[
 \frac{L(a,b)}2(A/a+B/b)
 \ge\frac{L(a,b)}{\sqrt{ab}}\sqrt{AB}
 \ge\sqrt{AB}.
\]

For the extension to bounded Lebesgue-measurable sets choose compact subsets whose areas approach A and B. Include finitely many original points approaching each horizontal extreme so that the compact projection diameters tend to a,b as well. The compact images are contained in D(U,V); monotonicity of outer measure and continuity of the logarithmic mean give (1). For bounded Borel masks the image is analytic and hence Lebesgue-measurable, but this fact is unnecessary for the outer-measure statement.

### Sharpness

Take U=V equal to the diamond \(|x|+|y|\le1\). Its area is 2. Its difference body is the diamond of radius 2, on which xy has image [-1,1] of length 2. Thus equality holds in the universal constant of (1). There cannot be an improvement in this constant by allowing nonconvexity or a long union of boost sectors.

## 2. Complex-place map

For bounded measurable complex-plane windows U,V, the map
\[
 (z,w)\longmapsto |z-w|^2
\]
has image measure at least
\[
 \frac4\pi\sqrt{|U||V|}.
 \tag{5}
\]
For compact sets, the difference set U-V lies in the full radial preimage of its squared-radius image D. Polar integration gives that preimage area exactly \(\pi|D|\), while planar Brunn–Minkowski gives \(|U-V|\ge(\sqrt{|U|}+\sqrt{|V|})^2\). Inner approximation gives the outer-measure form. Equal centered disks attain the constant.

## 3. Weighted transfer for Lebesgue spaces

We state the half-weight Prékopa–Leindler reduction used to handle correlations. Suppose a continuous map \(\Phi:X\times X\to Z\), between finite-dimensional Euclidean spaces, satisfies for all bounded measurable sets E,F
\[
 |\Phi(E,F)|^*\ge c\sqrt{|E||F|},
 \tag{6}
\]
where c>0 and star denotes outer measure. Let nonnegative bounded measurable functions f,g,h have bounded supports and satisfy
\[
 h(\Phi(x,y))\ge f(x)g(y)\quad\text{for all }x,y.
\]
Then
\[
 \int_Zh\ge c\|f\|_2\|g\|_2.
 \tag{7}
\]
For the application below the functions are Borel; no measurable selection of maximizing pairs is needed.

Let
\[
 F_0(s)=|\{x:f(x)^2>s\}|,\quad
 G_0(t)=|\{y:g(y)^2>t\}|,\quad
 H_0(u)=|\{z:h(z)>u\}|.
\]
For s,t>0, the image of the two strict threshold sets lies in \(\{h>\sqrt{st}\}\). Thus (6) implies
\[
 H_0(\sqrt{st})\ge c\sqrt{F_0(s)G_0(t)}.
\]
Set
\[
 f_1(v)=e^vF_0(e^v),\quad
 g_1(w)=e^wG_0(e^w),\quad
 h_1(y)=c^{-1}e^yH_0(e^y).
\]
These integrable measurable functions satisfy
\(h_1((v+w)/2)\ge\sqrt{f_1(v)g_1(w)}\).
The one-dimensional Prékopa–Leindler inequality gives
\(\int h_1\ge\sqrt{\int f_1\int g_1}\).
The substitutions s=e^v etc. and layer-cake integration yield (7).

Primary classical reference for the differential/integral inequality is H. J. Brascamp and E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems*, J. Functional Analysis 22 (1976), 366–389:
https://doi.org/10.1016/0022-1236(76)90004-5
The argument above spells out the change of variables and normalization used here.

## 4. Tensorization for fully correlated nonconvex windows

Suppose maps \(\Phi_i:X_i^2\to Z_i\), i=1,2, satisfy (6) with constants \(c_i\). Their coordinatewise product satisfies (6) with \(c_1c_2\), even for masks in \(X_1\times X_2\) that are not products.

For compact masks A,B, let D be their full image. It is compact. For x,y in the first source coordinate and z in the first target coordinate, define
\[
 f(x)=\sqrt{|A_x|},\quad g(y)=\sqrt{|B_y|},
 \quad h(z)=|D_z|/c_2.
\]
The sections are in the second coordinate. Fiber volumes of a compact set are Borel (indeed upper semicontinuous on a bounded ambient box by reverse Fatou), and supports are bounded.

For every x,y, the fiber \(D_{\Phi_1(x,y)}\) contains the entire \(\Phi_2\)-image of \(A_x\times B_y\). The second-coordinate bound gives
\(h(\Phi_1(x,y))\ge f(x)g(y)\), also when a fiber has zero measure. Applying (7) to the first map and using Fubini gives
\[
 |D|\ge c_1c_2\sqrt{|A||B|}.
\]
Inner approximation handles arbitrary bounded measurable masks with outer image measure. Induction proves the same result for any finite number of factors.

In a quadratic extension with r complexified and s split real places, the archimedean relative norm map is
\[
 \mathcal Q:\mathbb C^r\times(\mathbb R^2)^s\longrightarrow
             \mathbb R_{\ge0}^{\,r}\times\mathbb R^s,\qquad
 (z_j;x_\ell,y_\ell)\longmapsto
 (|z_j|^2;x_\ell y_\ell).
\]
Combining (1), (5), and the tensor theorem, for all bounded measurable Minkowski windows U,V,
\[
 \boxed{
 |\mathcal Q(U-V)|^*
 \ge (4/\pi)^r\sqrt{|U||V|}.}
 \tag{8}
\]
Equal Cartesian products of centered complex disks and centered real diamonds attain equality. In particular, when r=1 there is exactly one complex factor \(4/\pi\) and no loss per real split place. The normalized lattice-covolume factor is
\[
 (4/\pi)^r\,
 \frac{2^{-r}\sqrt{|\Delta_K|}}{\sqrt{\Delta_F}}
 =(2/\pi)^r\sqrt{|\Delta_K|/\Delta_F}.
 \tag{9}
\]

No assumption of convexity, a product window, matched centers, or independent choices at different places occurs in (8). It rules out an archimedean volume saving from these correlations or from increasing the number of hyperbolic sectors. This sharpens the elementary symmetric-convex strip bound while agreeing with its equality examples.

## 5. Exact scope: continuous images versus represented arithmetic values

Inequality (8) is a lower bound on continuous signed norm-image volume. A sparse lattice mask can realize many fewer norm elements than lie in that image. A fixed-field norm-element theorem in rectangular boxes does not by itself convert (8) into a lower bound for arbitrary discrete windows or a field-uniform count in irregular shapes.

The mixed norm/boost note 33b6757716660a9e5963d43daf499cdc5a55d7f4 supplies separate actual discrete results (bounded absolute-norm budgets and quartic contracting-tail injectivity). No discrete consequence is asserted here without such an additional representation argument.
