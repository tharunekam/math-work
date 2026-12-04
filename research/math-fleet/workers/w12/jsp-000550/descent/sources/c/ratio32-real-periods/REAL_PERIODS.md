# Period and logarithm enclosures for coefficient 3/2

For $C:z^2=36t^6+96t^5-300t^3+96t+81$ use the ordered differentials $(dt/z,t\,dt/z)$. All coordinates of the six chosen doubled Abelian logarithms and two primitive real periods have absolute value below $9/10$. Both the period matrix and its inverse have maximum absolute row sum below two. If $M$ denotes the Hermitian tangent matrix for the $2\Theta$ polarization, then $11I<M<18I$. The squared $M$-norm of each of the eight specified vectors is less than 17. The interval verification obtains these inequalities using exact rational comparisons.

The logarithms are ordered $2G_1,2G_2,2G_3,2G_4,2G_5,2D_a$. The first four are the classes of $(-1,15),(1,3),(-2,39),(2,57)$ minus $O_+$. The fifth is $[O_--O_+]$. Here $z/t^3\to\pm6$ at the two infinities. The positive real pole is $a=(3/2)^{1/5}$, with $P_a=(a,5(2a^3-3))$ on the negative sheet; $D_a=[P_a-O_+]$. If $I(B)=\int_B(1,t)dt/\sqrt{f(t)}$ uses the positive real square root, the six doubled representatives are
$$
-2I([-1,\infty)),\ -2I([1,\infty)),\ -2I([-2,\infty)),\
-2I([2,\infty)),\ -2I(\mathbb R),\ -2I((-\infty,a]).
$$
The upper sheet limits are $O_+$ as $t\to+\infty$ and $O_-$ as $t\to-\infty$. The negative sheet at negative infinity instead limits to $O_+$, which gives the last sign.

The three upper roots lie in separate disks of radius $1/100$ around $(-2012+1273i)/1000$, $(-397+429i)/1000$, $(1076+72i)/1000$. The verifier proves all six isolations by Rouché's theorem with rational Taylor coefficients. Thus all six roots are nonreal; the inverse image of the upper hemisphere is a torus with one boundary. The two doubled arcs between adjacent upper roots give an integral homology basis of this torus and their conjugates give a basis on the other half. The sums of conjugate cycles therefore give a primitive real-period basis. For upper roots $r,s$ the substitution $t=(r+s+(s-r)\sin u)/2$ leaves the analytic integrand $(1,t)/(6i\prod_{w\ne r,s}\sqrt{t-w})$; the principal branches are continuous along the interval. The signs of the two real periods are prescribed by the signs of their first coordinates, positive and negative respectively.

Writing $U$ for the two upper period columns, $P=2\operatorname{Re}U$ is the real-period matrix. Use the Riemann bilinear relations to compute the real symmetric Hodge matrix $H$ as the positive-definite sign of $\operatorname{Im}(U_{k1}\overline{U_{l2}}-U_{k2}\overline{U_{l1}})$. The canonical tangent matrix is $M=2H^{-1}$. These topology and metric arguments are given in detail in the [coefficient-two period certificate](../ratio2-real-periods/REAL_PERIODS.md). The leading coefficient six in the arc integrand is specific to the present curve. The computed matrices, approximately, are
$$
P=\begin{pmatrix}.480842&-.871613\\-.592171&-.470381\end{pmatrix},
\quad
P^{-1}=\begin{pmatrix}.633660&-1.174170\\-.797727&-.647754\end{pmatrix},
\quad
M=\begin{pmatrix}16.636899&-.926363\\-.926363&12.635344\end{pmatrix}.
$$

The high-precision computation uses the [fixed-point Taylor and rectangle method](../ratio2-real-periods/HIGH_PRECISION.md). Both contours contain precisely the required two upper roots, and each high-precision period is oriented by its certified first-coordinate sign. The powers-of-two sequence used for the algebraic endpoint now converges to $(3/2)^{1/5}$. The sextic polynomial substitution and the panel recurrence are as in the shared source; the coefficient vector for this sextic is supplied locally. On the tiny omitted interval next to $a$ the derivative bound $|f'(t)|<4000$ for $1<t<1.2$, together with $f(a)>4$, implies $f(t)>1$. This validates the stated end correction at all supplied precisions.

The JSON format has rows for the six doubled point logs and columns for the two periods. Each coordinate is an inclusive interval of integer strings divided by $10^d$, where $d$ is the stated decimal exponent. The 64- and 512-place artifacts also contain the inverse period and full Hermitian matrices. The 18,000-place artifact supplies the sixteen components of the eight log vectors. Two runs with distinct contours and interval subdivisions are compared to the same data.

## Reproduction

Use python-flint 0.9.0 (FLINT 3.6.0), Python 3, a C++17 compiler and GMP. Progress lines from the high-precision driver report panel counts and orders on stderr. Run the commands from this directory.

    sha256sum -c MANIFEST.sha256
    sha256sum -c DEPENDENCIES.sha256
    python3 integrate.py --digits 64 | cmp - periods64.json
    python3 integrate.py --digits 512 | cmp - periods512.json
    python3 bounds.py | cmp - bounds.json
    g++ -O3 -std=c++17 ../ratio2-real-periods/taylor.cpp -lgmpxx -lgmp -o /tmp/c32-real-taylor
    python3 fast_integrate.py --binary /tmp/c32-real-taylor --workers 3 > /tmp/c32-real.json
    cmp /tmp/c32-real.json periods18000.json
    python3 fast_integrate.py --binary /tmp/c32-real-taylor --workers 3 --cross-check > /tmp/c32-real-cross.json
    cmp /tmp/c32-real-cross.json periods18000.json
    python3 verify_high.py | cmp - high-verification.json
