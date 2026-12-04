# Real elliptic logarithms for length six

For the four ratios $r=b/a$ in the order $2,5,10,5/2$, the packet encloses five real scalar logarithms on each integral elliptic model. The first three are doubled logs of the signed integral Mordell–Weil basis from the direct Magma receipt. The fourth is a doubled log of the real point at infinity of the original plane cubic, mapped to the elliptic model. The fifth is the primitive positive real period. Each enclosure has width below $2^{-14940}$. Every chosen scalar has absolute value below $2.3$, its squared $2[O]$-norm is below 100, the reciprocal real period is below $1.5$, and the $2[O]$ Hermitian metric coefficient is below 19. The files also give the numerical metric and inverse period for each curve.

## Differential and sign of the short logarithm

Write $G(T)=(T-1)(T-9)(T-25)$ and $G(Y)=rG(X)$, with $X=(2n+7)^2$ for the first interval. The real solution in question has $Y>X$. Put $w=X-1$, $l=(Y-1)/w$. Its equation becomes
\[
 F=(l^3-r)w^2-32(l^2-r)w+192(l-r)=0.
\]
Define
\[
 h=\frac{(l^3-r)w-16(l^2-r)}8
  =2(l^2-r)-\frac{24(l-r)}w .
\]
Then $h^2=l^4+3rl^3-8rl^2+3rl+r^2$. For the quartic map use
\[
 x=\frac{2r(h+r)+3rl}{l^2},\qquad
 y=\frac{(x^2-4r^2)l-3rx-6r^3}{2r},\qquad (x_E,y_E)=(a^2x,a^3y).
\]
The integral equation is $y_E^2=x_E^3-8abx_E^2+5a^2b^2x_E+a^2b^2(9b^2+32ab+9a^2)$. The numerator of the proposed curve equation vanishes modulo the quartic. Differentiating the map gives $dx/(2y)=-dl/(2h)$, and differentiating $F$ uses $F_w=16h$, $F_l=G'(Y)$. These equalities give the invariant form
\[
 \omega=\frac{dx_E}{2y_E}=\frac{8\,dX}{aG'(Y)} .
\]
The exact polynomial reductions are in `algebra.py`.

For $X\ge100$ there is a unique exterior branch $Y>X$. On it $G$ is strictly increasing, $Y/X\to\gamma=r^{1/3}$ and $l\to\gamma$. Its elliptic limiting point $P_\gamma$ comes from $l=\gamma$, $h=2(\gamma^2-r)$. This fixes the signed pole in all four cases. For $Y\ge100$, $G'(Y)=3Y^2-70Y+259\ge2Y^2$. The undoubled real log on the path from the limiting point to the current point is negative and satisfies
\[
 \left|\int_{P_\gamma}^{P}\omega\right|
 \le \frac4a\int_X^\infty\frac{ds}{s^2}
 =\frac4{aX}.
\]
The relation using doubled logarithms therefore uses $8/(aX)$. This bound is stated in the original squared center $X$.

## Elliptic integrals

Write the right-hand side of the integral model as $f(x)=(x-e)(x-u)(x-\bar u)$ with $e$ real and $\operatorname{Im}u>0$. Each cubic has negative discriminant, verified over the integers. The real locus is connected. For points $P=(x,y)$ with $y\ne0$ put
\[
 J(x)=\int_x^\infty \frac{ds}{2\sqrt{f(s)}}=R_F(x-e,x-u,x-\bar u).
\]
Indeed, after translating the lower endpoint the conjugate pair under the square root gives a positive real factor along the ray of integration. The representative log of $P$ obtained from infinity is $-\operatorname{sgn}(y)J(x)$. The primitive real period is $\Omega=2J(e)$ by traversing the real oval once. The outputs are two times these signed representatives for each of the four points. [Carlson's integral, DLMF 19.16.1](https://dlmf.nist.gov/19.16.E1)

The second evaluation uses $d=|u-e|$, $m=(1+(\operatorname{Re}u-e)/d)/2$ and $t=\sqrt{(x-e)/d}$. Changing $s=e+d v^2$ and then setting $\theta=2\arctan v$ gives
\[
 J(x)=\frac1{2\sqrt d}\int_{2\arctan t}^{\pi}\frac{d\theta}{\sqrt{1-m\sin^2\theta}},
 \qquad \Omega=\frac{2K(m)}{\sqrt d}.
\]
The code folds at $\pi/2$ and evaluates incomplete Legendre integrals at arguments in $(0,\pi/2)$. Each interval must meet the independently computed Carlson enclosure. At 512 decimal digits the direct ball quadrature of this real integrand also certifies every log, period and duplication control. Each doubled representative is compared with the separately evaluated reduced log of the elliptic double, using the exact tangent formula. Their difference must enclose exactly one of $-\Omega,0,\Omega$.

## Polarization metric

The star arcs from $e$ to $\bar u,u$ lift to two closed cycles. Orient the outgoing branches by the local coordinate $\sqrt{x-e}$ positive to the right of $e$. The two cycles meet once transversely at $e$, hence form a symplectic basis up to sign. Their periods are $\bar U,U$ where
\[
 U=\frac{2\sqrt{u-e}}{\sqrt{f'(e)}}K\!\left(\frac{u-e}{\bar u-e}\right).
\]
To see the formula on the upper arc, substitute $x=e+(u-e)\sin^2\theta$ and double the outgoing integral. The remaining factor under the square root starts at one and has nonreal slope, which fixes the principal continuation. The code verifies $2\operatorname{Re} U=\Omega$ by overlap with the independently computed primitive real period, and $\operatorname{Im}U>0$. The area of a fundamental parallelogram for $\omega$ is $\Omega\operatorname{Im}U$. Thus the principal tangent Hermitian matrix is $1/(\Omega\operatorname{Im}U)$, and the matrix for $2[O]$ is $2/(\Omega\operatorname{Im}U)$. [Gaudron, formula (1)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

## Files and reproduction

The directory names are `r2`, `r5`, `r10` and `r5over2`. As in the length-five certificates, each coordinate is an inclusive lower and upper integer string divided by $10^d$, with $d$ the stated exponent. The four doubled-point logarithms are rows; the single entry of the real period matrix is $\Omega$. The ordinary integer basis coordinates and their signs are compared with the supplied Magma transcript in order. The numerical code verifies the exact integral curve equation of every basis point.

Use Python 3, SymPy and python-flint 0.9.0 with FLINT 3.6.0. Run from this directory.

    sha256sum -c MANIFEST.sha256
    sha256sum -c DEPENDENCIES.sha256
    python3 algebra.py | cmp - algebra.json
    for r in 2 5 10 5over2; do
      python3 periods.py "$r" --basis basis.json --digits 4500 | cmp - "r$r/periods4500.json" || exit
      python3 periods.py "$r" --basis basis.json --digits 512 --quadrature | cmp - "r$r/periods512.json" || exit
    done
    python3 verify.py | cmp - verification.json
